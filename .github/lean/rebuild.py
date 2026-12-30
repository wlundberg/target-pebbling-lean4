"""Reproduce the audited export in a separate build, then export comparison fixtures."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "checks"))
import verify_lean as audit

LAB = Path("/lab")
GOALS = ["GP.Game.example92", "GP.Game.refutation"]
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
QUOTIENT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
# Comparator requires these Lean primitives even when the proof export omits them.
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
    "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()


def corrupt_copy(proof, expanded):
    """Replace exactly one proof term with its type, in disposable negative controls."""
    names = {0: ""}
    replaced = 0
    invalid = LAB / "stage/invalid.ndjson"
    with proof.open("rb") as src, invalid.open("wb") as out:
        for line in src:
            if b'"in":' in line or b'"thm":' in line:
                row = json.loads(line)
                if "in" in row:
                    part = row.get("str", row.get("num"))
                    parent = names[part["pre"]]
                    names[row["in"]] = (parent + "." if parent else "") + str(part.get("str", part.get("i")))
                if "thm" in row and names[row["thm"]["name"]] == GOALS[0]:
                    term = row["thm"]
                    audit.require(term["type"] != term["value"], "Control already invalid")
                    old = b'"value":' + str(term["value"]).encode()
                    line = line.replace(old, b'"value":' + str(term["type"]).encode())
                    audit.require(json.loads(line)["thm"]["value"] == term["type"], "Control mutation failed")
                    replaced += 1
            out.write(line)
    audit.require(replaced == 1, "Missing or duplicate example92")
    suffix = expanded.read_bytes()[proof.stat().st_size:]
    (LAB / "stage/BadProof.ndjson").write_bytes(invalid.read_bytes() + suffix)


def main():
    receipt = json.loads(audit.RECEIPT.read_text())
    tmp = LAB / "compiled"
    files = audit.snapshot()
    audit.require({audit.relative(p): h for p, h in files.items()} == receipt["sha256"], "Inputs changed")
    audit.require(audit.revisions() == receipt["package_revisions"], "Dependency revisions changed")
    modules, order, code, _ = audit.prepare(files, tmp)
    env, tools, version = audit.toolchain(tmp)
    print(version)
    audit.require({k: audit.sha(v) for k, v in tools.items()} == receipt["tool_sha256"], "Toolchain changed")
    original, family, origins, axioms = audit.compile_all(tmp, env, tools, modules, order, code)
    names = original + family
    audit.require(names == receipt["audited_declarations"] and len(names) == 266 and
                  origins == receipt["declaration_modules"] and axioms == receipt["axioms"],
                  "Public statements or axioms differ between builds")

    def export(module, entries, dest, cwd=tmp, environment=env):
        with dest.open("xb") as out:
            subprocess.run([tools["leanexport"], module, "--", *entries], cwd=cwd, env=environment,
                           stdout=out, check=True)
        print(dest, audit.sha(dest), dest.stat().st_size)

    proof = LAB / "proof.ndjson"
    export("PTarget", names, proof)
    audit.inspect_export(proof, names)
    audit.require(audit.sha(proof) == receipt["external_checkers"]["uncompressed_sha256"],
                  "Rebuilt export differs from the six-check replay")
    expanded = LAB / "stage/WithPrimitives.ndjson"
    export("PTarget", names + QUOTIENT + AXIOMS + PRIMITIVES, expanded)
    audit.inspect_export(expanded, names)
    audit.require(expanded.read_bytes().startswith(proof.read_bytes()), "Original proof bytes changed")
    corrupt_copy(proof, expanded)

    # Challenge has access to Mathlib, never to the compiled solution. Placeholders
    # occur only in this specification and the isolated incomplete test case.
    ch = LAB / "challenge"
    specenv = dict(env, LEAN_PATH=str(ch) + os.pathsep + env["LEAN_PATH"].split(os.pathsep, 1)[1])
    spec = (HERE / "Challenge.lean.in").read_text()
    audit.require(spec.count("2159 ≤") == 1, "Unexpected challenge statement")
    for mod, text in [("Challenge", spec), ("Negative", spec.replace("2159 ≤", "2158 ≤")),
                      ("Controls", (HERE / "Controls.lean.in").read_text())]:
        (ch / f"{mod}.lean").write_text(text)
        subprocess.run([tools["lean"], "-o", mod + ".olean", mod + ".lean"], cwd=ch, env=specenv, check=True)
        if mod == "Controls":
            export(mod, ["validTest"], LAB / "good.ndjson", ch, specenv)
            export(mod, ["incompleteTest"], LAB / "hole.ndjson", ch, specenv)
        else:
            export(mod, QUOTIENT + GOALS + AXIOMS + PRIMITIVES, LAB / f"{mod}.ndjson", ch, specenv)


if __name__ == "__main__":
    main()
