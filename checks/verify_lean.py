"""Build the proofs in isolation, check their axioms and replay the proof terms.

Run python3 -B checks/verify_lean.py from the repository root. The optional
MATHLIB_PACKAGES variable selects a directory of built Lake dependencies.
The six checkers and leanexport must be in the Lean toolchain bin or PATH.
A successful run writes a fresh receipt under .lake/verification.
"""
from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


SCRIPT = Path(__file__).resolve()
AUDIT = SCRIPT.parent
ROOT = AUDIT.parent
PROOFS = ROOT / "Proofs"
CHECK = AUDIT / "TargetPebblingAudit.lean"
ORIGINAL = {
    "Balance", "CoreGraph", "Ends", "Final", "Legal", "Lower",
    "Miss", "Road", "Site", "Split", "SplitTarget", "Upper",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECEIPT = ROOT / ".lake/verification/lean.json"
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|"
    r"ofReduceBool|ofReduceNat|trustCompiler|lcProof|run_cmd|run_tac)\b"
)
# Ask Lean for public, source-authored theorems, including attributed declarations
# and nested names. Generated equation and recursor lemmas have no source range.
INVENTORY = """import PTarget
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if (Name.isPrefixOf `GP name || Name.isPrefixOf `FP name || Name.isPrefixOf `TP name) && info.isTheorem &&
        !name.isInternal then
      if let some idx := env.getModuleIdxFor? name then
        if (← findDeclarationRanges? name).isSome then
          IO.println s!"THEOREM {env.header.moduleNames[idx.toNat]!} {name}"
"""


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def relative(path):
    return Path(os.path.relpath(path, ROOT)).as_posix()


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for buf in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(buf)
    return digest.hexdigest()


def snapshot():
    modules = sorted(PROOFS.glob("*.lean"))
    names = {m.stem for m in modules}
    require(len(names) == 50 and ORIGINAL <= names, "Unexpected proof module set")
    inputs = [SCRIPT, CHECK, AUDIT / "nanoda.json", ROOT / "lean-toolchain",
              ROOT / "lake-manifest.json", ROOT / "lakefile.toml", *modules]
    return {p: sha(p) for p in inputs}


def clean(text):
    """Remove nested comments and quoted strings without joining tokens."""
    out, depth, quoted, i = [], 0, False, 0
    while i < len(text):
        c = text[i]
        pair = text[i:i + 2]
        if quoted:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                quoted = False
        elif pair == "/-":
            depth += 1
            out.append(" ")
            i += 2
            continue
        elif depth and pair == "-/":
            depth -= 1
            i += 2
            continue
        elif not depth:
            if pair == "--":
                i = text.find("\n", i)
                if i < 0:
                    break
                continue
            if c == '"':
                quoted = True
            else:
                out.append(c)
                i += 1
                continue
        out.append("\n" if c == "\n" else " ")
        i += 1
    require(not depth and not quoted, "Unterminated Lean comment or string")
    return "".join(out)


def prepare(files, tmp):
    modules = {}
    code = {}
    lines = Counter()
    for path, digest in files.items():
        if path.suffix != ".lean":
            continue
        src = tmp / path.name
        require(not src.exists(), f"Duplicate module {src.stem}")
        shutil.copyfile(path, src)
        require(sha(src) == digest, f"Source changed while copying {src.name}")
        raw = src.read_text(encoding="utf-8")
        code[src.stem] = clean(raw)
        for i, line in enumerate(code[src.stem].splitlines(), 1):
            hit = BANNED.search(line)
            if hit:
                raise RuntimeError(f"{src.name}:{i} forbidden token {hit[0]}")
        if path != CHECK:
            modules[src.stem] = path
            lines[path.parent] += len(raw.splitlines())
    graph = {}
    for mod in sorted(modules):
        imports = re.findall(r"(?m)^\s*import\s+([\w.]+)", code[mod])
        graph[mod] = [m for m in imports if m in modules]
    order = list(TopologicalSorter(graph).static_order())
    reachable = {"PTarget"}
    for mod in reversed(order):
        if mod in reachable:
            reachable.update(graph[mod])
    require(reachable == set(order), f"Missing imports in PTarget: {set(order) - reachable}")
    return modules, order, code, lines


def run(cmd, cwd, env, **kwargs):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                          stderr=subprocess.PIPE, stdout=kwargs.pop("stdout", subprocess.PIPE),
                          **kwargs)
    log = (proc.stdout or "") + proc.stderr
    require(proc.returncode == 0, f"{Path(cmd[0]).name} exit {proc.returncode}\n{log[-6000:]}")
    require("warning:" not in log.lower(), f"Unexpected warning\n{log[-3000:]}")
    return log


def revisions():
    """Compare local dependency checkouts with Lake when Git metadata is available."""
    packages = Path(os.environ.get("MATHLIB_PACKAGES") or ROOT / ".lake/packages").resolve()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    report = {}
    for entry in manifest["packages"]:
        name = entry["name"]
        repo = packages / name
        if not (repo / ".git").exists() or not shutil.which("git"):
            report[name] = None
            continue
        def git(*args):
            return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
        head = git("rev-parse", "HEAD")
        require(head == entry["rev"], f"Wrong checkout for {name}")
        require(not git("diff", "--name-only", "HEAD", "--", "*.lean", "lean-toolchain",
                        "lakefile.toml", "lake-manifest.json"), f"Modified tracked source in {name}")
        report[name] = head
    return report


def toolchain(tmp):
    packages = Path(os.environ.get("MATHLIB_PACKAGES") or ROOT / ".lake/packages").resolve()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    paths = [packages / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(),
            "Missing Mathlib build. Set MATHLIB_PACKAGES to compiled Lake packages.")
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("LEAN_") and k != "ELAN_TOOLCHAIN"}
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp] + [p for p in paths if p.is_dir()]))
    # Resolve elan in the repository. All compilation uses the resolved
    # compiler directly in the isolated directory, with relative source names.
    launcher = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")
    prefix = Path(run([launcher, "--print-prefix"], ROOT, env).strip())
    # leanchecker starts lean by name. Pin that subprocess to the same compiler.
    env["PATH"] = str(prefix / "bin") + os.pathsep + os.environ.get("PATH", os.defpath)
    tools = {}
    for name in ("lean", "leanchecker", "leanexport", "lean4lean", "nanoda_bin",
                 "con-leche", "con-ron", "leanchecker-paranoid"):
        binary = prefix / "bin" / name
        if not binary.is_file():
            binary = Path(shutil.which(name) or "")
        require(binary.is_file(), f"Missing tool {name}")
        tools[name] = binary
    version = run([tools["lean"], "--version"], tmp, env).strip()
    require("version 4.36.0," in version, f"Wrong compiler: {version}")
    return env, tools, version


def audit_names(output, names):
    # #print axioms may break one axiom list over several lines.
    rows = re.findall(r"(?m)^'([^'\n]+)' (?:does not depend on any axioms|"
                      r"depends on axioms:\s*\[([^\]]*)\])\s*$", output)
    found = Counter(name for name, _ in rows)
    require(found == Counter(names), f"Axiom audit missing or duplicate: {found - Counter(names)}, "
            f"{Counter(names) - found}")
    result = {}
    for name, raw in rows:
        deps = {a.strip() for a in raw.split(",") if a.strip()}
        require(deps <= ALLOWED, f"{name} relies on forbidden axioms {deps - ALLOWED}")
        result[name] = sorted(deps)
    return result


def compile_all(tmp, env, tools, modules, order, code):
    def lean(*args):
        return run([tools["lean"], "-DwarningAsError=true", *args], tmp, env)

    for mod in order:
        print(f"Compiling {mod}.lean", flush=True)
        lean("-o", mod + ".olean", mod + ".lean")
    print("Inspecting public theorems and their axioms", flush=True)
    (tmp / "Inventory.lean").write_text(INVENTORY, encoding="utf-8")
    inventory = lean("Inventory.lean")
    origins = {}
    for mod, name in re.findall(r"(?m)^THEOREM (\w+) ((?:TP|FP|GP)\.[\w.']+)$", inventory):
        require(mod in modules and name not in origins, f"Unexpected theorem {mod} {name}")
        origins[name] = mod
    require(sum(m.startswith("G") for m in origins.values()) == 80 and
            sum(n.startswith("GP.Game.") for n in origins) == 35 and
            len(origins) == 266, "Grid or existing inventory changed")
    # Guard the inventory against omissions and accidental changes in metadata.
    for mod in modules:
        count = len(re.findall(r"(?m)^[ \t]*(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\b", code[mod]))
        require(count == list(origins.values()).count(mod), f"Theorem count mismatch in {mod}")
    original = sorted(n for n, m in origins.items() if m in ORIGINAL)
    family = sorted(set(origins) - set(original))
    require(len(original) == 60 and {"TP.counterexample", "FP.verified", "GP.verified", "GP.witness", "GP.grid_bounds",
            "GP.family", "GP.four", "GP.small", "GP.limit_ratio", "GP.arbitrary_ratio", "GP.bound_limit",
            "GP.Game.refutation", "GP.Game.extremal_lower", "GP.Game.example92",
            "GP.Game.equivalent", "GP.Game.Twelve.original_maximum"} <= origins.keys(),
            "Incomplete public theorem set")
    static_checks = re.findall(r"(?m)^\s*#check\s+@?([\w.']+)", code[CHECK.stem])
    require(Counter(static_checks) == Counter(original), "Original #check list mismatch")
    static = audit_names(lean(CHECK.name), original)
    # Check every source-authored theorem again in the combined import environment.
    audit = "import PTarget\n" + "".join(
        f"#check @{n}\n#print axioms {n}\n" for n in original + family)
    (tmp / "AllEndpoints.lean").write_text(audit, encoding="utf-8")
    axioms = audit_names(lean("AllEndpoints.lean"), original + family)
    require(all(axioms[n] == static[n] for n in original), "Axiom reports disagree")
    return original, family, origins, axioms


def inspect_export(proof, expected):
    # Resolve the Lean export's interned names. Seeing a string with the right
    # suffix does not establish that its actual theorem was exported.
    names = {0: ""}
    theorems, axioms = set(), set()
    with proof.open("rb") as stream:
        meta = json.loads(next(stream))["meta"]
        for line in stream:
            if b'"in":' not in line and b'"thm":' not in line and b'"axiom":' not in line:
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                pre = names[part["pre"]]
                names[row["in"]] = (pre + "." if pre else "") + str(part.get("str", part.get("i")))
            if "thm" in row:
                name = names[row["thm"]["name"]]
                require(name not in theorems, f"Duplicate theorem in export: {name}")
                theorems.add(name)
            if "axiom" in row:
                axioms.add(names[row["axiom"]["name"]])
    require(not (set(expected) - theorems), f"Missing proof terms: {set(expected) - theorems}")
    require(axioms == ALLOWED, f"Unexpected exported axiom set: {axioms}")
    return meta


def checker_prefix():
    """Provide stack space for deeply nested proof terms on the main thread."""
    if os.name == "posix":
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 65520 * 1024
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        if soft != resource.RLIM_INFINITY and soft < target:
            try:
                resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
            except (ValueError, OSError):
                # macOS Python can reject raising its own stack even when the
                # limit is available to child processes. Set only the child's
                # soft limit and pass its complete argv without interpolation.
                return ["/bin/sh", "-c", 'ulimit -Ss "$1" && shift && exec "$@"',
                        "checker", str(target // 1024)]
    return []


def external(tmp, env, tools, names):
    start = time.monotonic()
    print("Replaying PTarget in a fresh kernel", flush=True)
    replay = run([tools["leanchecker"], "--fresh", "--verbose", "PTarget"], tmp, env)
    require("replaying PTarget with --fresh" in replay, "Missing fresh replay confirmation")
    print(f"Exporting {len(names)} public theorems", flush=True)
    proof = tmp / "extension.jsonl"
    with proof.open("wb") as stream:
        run([tools["leanexport"], "PTarget", "--", *names], tmp, env, stdout=stream)
    meta = inspect_export(proof, names)
    before = sha(proof)
    prefix = checker_prefix()
    env = dict(env, RUST_MIN_STACK="67108864")
    print("Checking export with Lean4Lean", flush=True)
    output = run([*prefix, tools["lean4lean"], "--config:recDepth=131072", "--import", proof.name],
                 tmp, env)
    result = re.search(r"(?m)^checked (\d+) declarations\s*$", output)
    require(result and "found a problem" not in output, f"Lean4Lean failed: {output[-2000:]}")
    print("Checking the same export with Nanoda", flush=True)
    config = AUDIT / "nanoda.json"
    cfg = json.loads(config.read_text(encoding="utf-8"))
    require(cfg["use_stdin"] and cfg["unpermitted_axiom_hard_error"] and
            set(cfg["permitted_axioms"]) == ALLOWED, "Invalid Nanoda configuration")
    with proof.open("rb") as stream:
        output = run([*prefix, tools["nanoda_bin"], config], tmp, env, stdin=stream)
    nanoda = re.search(r"(?m)^Checked (\d+) declarations with no errors\s*$", output)
    require(nanoda, f"Nanoda failed: {output[-2000:]}")
    counts = {}
    for name in ("con-leche", "con-ron"):
        print(f"Checking the same export with {name} in verified mode", flush=True)
        output = run([*prefix, tools[name], "--verified", "--jobs=2", proof.name], tmp, env)
        accepted = re.search(rf"(?m)^{name}: accepted ([1-9]\d*) declarations \(--verified\)\s*$", output)
        require(accepted, f"Missing verified acceptance from {name}: {output[-2000:]}")
        counts[name] = int(accepted[1])
        print(accepted[0].strip(), flush=True)
    print("Replaying the same export with leanchecker-paranoid", flush=True)
    output = run([*prefix, tools["leanchecker-paranoid"], "--from-export", proof.name], tmp, env)
    require("Lean default kernel accepts the solution" in output.splitlines(),
            f"Missing leanchecker-paranoid acceptance: {output[-2000:]}")
    print("leanchecker-paranoid accepted the export", flush=True)
    require(sha(proof) == before, "Export changed while being checked")
    return dict(ran_live=True, seconds=round(time.monotonic() - start, 3),
                leanchecker_fresh_exit=0, replay="PTarget --fresh", leanexport_exit=0,
                export_metadata=meta, exported_endpoints=len(names), uncompressed_sha256=before,
                lean4lean_exit=0, lean4lean_declarations=int(result[1]),
                nanoda_exit=0, nanoda_declarations=int(nanoda[1]),
                con_leche_exit=0, con_leche_declarations=counts["con-leche"],
                con_ron_exit=0, con_ron_declarations=counts["con-ron"],
                con_leche_mode="verified", con_ron_mode="verified", leanchecker_paranoid_exit=0)


def main():
    require(len(sys.argv) == 1, "Usage: python3 -B checks/verify_lean.py")
    t0 = time.monotonic()
    files = snapshot()
    dependencies = revisions()
    unverified = sorted(name for name, revision in dependencies.items() if revision is None)
    if unverified:
        print("Warning: could not confirm dependency revisions for " + ", ".join(unverified)
              + ". Install Git and use package checkouts with Git metadata to verify them.",
              file=sys.stderr, flush=True)
    with tempfile.TemporaryDirectory(prefix="pebbling-") as directory:
        tmp = Path(directory).resolve()
        modules, order, code, lines = prepare(files, tmp)
        env, tools, version = toolchain(tmp)
        binaries = {name: sha(path) for name, path in tools.items()}
        print(version, flush=True)
        original, family, origins, axioms = compile_all(tmp, env, tools, modules, order, code)
        names = original + family
        checked = external(tmp, env, tools, names)
        nanoda_version = run([tools["nanoda_bin"], "--help"], tmp, env).splitlines()[0]
        require(files == snapshot(), "Sources changed while being verified")
        require(binaries == {name: sha(path) for name, path in tools.items()},
                "Checker binaries changed while being verified")
        require(revisions() == dependencies, "Dependency revisions changed during verification")
        hashes = {relative(p): digest for p, digest in files.items()}
        receipt = dict(
            verified_at_utc=datetime.now(timezone.utc).isoformat(),
            live_audit_seconds=round(time.monotonic() - t0, 3),
            lean_version=version, package_revisions=dependencies, nanoda_version=nanoda_version, tool_sha256=binaries,
            proof_modules=len(modules), proof_lines=lines[PROOFS],
            total_lean_files_scanned=len(code), escape_hits=0,
            lean_warnings=0, compile_order=order, reference_declarations=original,
            family_declarations=family, audited_endpoints=len(names), audited_declarations=names,
            declaration_modules=origins, axioms=axioms, allowed_axioms=sorted(ALLOWED),
            axioms_union=sorted(set().union(*axioms.values())), external_checkers=checked,
            sha256=hashes,
        )
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=RECEIPT.parent) as staging:
            record = Path(staging) / RECEIPT.name
            record.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n",
                              encoding="utf-8")
            record.replace(RECEIPT)
    print(f"Receipt: {relative(RECEIPT)}")
    print(f"Verified {len(names)} public theorems. Lean4Lean checked "
          f"{checked['lean4lean_declarations']} declarations and Nanoda checked "
          f"{checked['nanoda_declarations']}.", flush=True)
    print("All six checks passed: Lean kernel, Lean4Lean, Nanoda, con-leche, con-ron, "
          "leanchecker-paranoid.", flush=True)


if __name__ == "__main__":
    main()
