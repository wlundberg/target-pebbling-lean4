"""Require native acceptance, test the rejection paths and extend the fresh Lean receipt."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rebuild import LAB, AXIOMS, GOALS, audit
from verify_lean import require, sha

EXTRA = ("con-agua", "doppio", "soulgem")
EXTERNAL = (*EXTRA, "lean4lean", "nanoda", "con-leche", "con-ron", "leanchecker-paranoid")
ENV = {"PATH": "/lab/lean/bin:/usr/bin:/bin", "HOME": "/lab/home",
       "LANG": "C.UTF-8", "RUST_MIN_STACK": "67108864"}
BOX = ["bwrap", "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root",
       "--tmpfs", "/tmp", "--dev", "/dev", "--proc", "/proc", "--unshare-all",
       "--die-with-parent", "--new-session", "--chdir", str(LAB), "--"]
ADAPTER = ["/usr/bin/python3", "-I", "-B", "/lab/task/check.py"]
EXPANDED = "stage/WithPrimitives.ndjson"


def run(cmd, expected=0, marker=None):
    proc = subprocess.run(cmd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=620)
    if proc.returncode != expected or (marker and marker not in proc.stdout):
        raise RuntimeError(f"Unexpected result {proc.returncode} for {cmd[-3:]}\n{proc.stdout[-3000:]}")
    if expected == 0:
        print(proc.stdout.strip())
    else:
        print("Expected rejection confirmed", marker)
    return proc


def native_checks(prefix):
    box = prefix + BOX
    exits = {}
    for kind in EXTRA:
        check = box + ADAPTER + [kind]
        result = run(check + ["proof.ndjson"])
        exits[kind.replace("-", "_") + "_exit"] = result.returncode
        run(check + ["good.ndjson"])
        run(check + ["stage/invalid.ndjson"], 1, kind + " exit 1")
        run(check + ["hole.ndjson"], 1, "UNPROVED declaration" if kind == "soulgem" else kind + " exit 2")
        print("PASS native", kind, "on original, valid, corrupted and incomplete fixtures")

    compare = box + ["task/con-agua/checker", "--compare"]
    require(run(compare + ["Challenge.ndjson", EXPANDED]).stdout.splitlines() == ["accept"],
            "con-agua did not accept the challenge")
    run(compare + ["Negative.ndjson", EXPANDED], 1, "rejected")

    cfg = dict(challenge_module="Challenge", solution_module="PTarget",
               theorem_names=GOALS, permitted_axioms=AXIOMS)
    Path("strict.json").write_text(json.dumps(cfg))
    cfg["external_kernels"] = {name: ADAPTER + [name] for name in EXTERNAL}
    Path("combined.json").write_text(json.dumps(cfg))

    def comparator(config, challenge, solution):
        return prefix + ["/lab/lean/bin/lake", "comparator", "--config", config + ".json",
                         "--challenge-from-export", challenge + ".ndjson", "--solution-from-export", solution]

    run(comparator("strict", "Negative", EXPANDED), 1, "statement do not match")
    run(comparator("strict", "Challenge", "stage/BadProof.ndjson"), 1, "kernel rejected the solution")
    result = run(comparator("combined", "Challenge", EXPANDED), marker="Your solution is okay!")
    for name in (*EXTERNAL, "Lean default"):
        require(name + " kernel accepts the solution" in result.stdout.splitlines(),
                f"Missing acceptance from {name}")
    require("UNPROVED" not in result.stdout and "rejected" not in result.stdout, "Unexpected kernel output")
    return dict(**exits, comparator_exit=result.returncode, soulgem_unproved=result.stdout.count("UNPROVED"),
                negative_controls_passed=True)


def main():
    start = time.monotonic()
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "Need native Linux x86-64")
    receipt = json.loads(audit.RECEIPT.read_text())
    os.chdir(LAB)
    Path("home").mkdir()
    shutil.copyfile(HERE / "check.py", "task/check.py")
    shutil.copyfile(audit.AUDIT / "nanoda.json", "task/nanoda.json")
    inputs = [*Path(".").glob("*.ndjson"), *Path("stage").glob("*.ndjson"),
              Path("task/check.py"), Path("task/nanoda.json")]
    binaries = {"con-agua": "task/con-agua/checker", "doppio": "task/doppio", "soulgem": "task/soulgem",
                "comparator": "lean/bin/comparator", "lake": "lean/bin/lake"}
    hashes = {name: sha(Path(path)) for name, path in binaries.items() if Path(path).is_file()}
    require(set(EXTRA) <= hashes.keys(), "Missing checker binary")
    before = {p: sha(p) for p in inputs}
    require(before[Path("proof.ndjson")] == receipt["external_checkers"]["uncompressed_sha256"],
            "Wrong proof export")
    # Ubuntu can restrict unprivileged user namespaces. Keep bubblewrap active in
    # either case, pass only the four environment variables above to the launcher.
    prefix = []
    if subprocess.run(BOX + ["/bin/true"], env=ENV, stderr=subprocess.PIPE).returncode:
        prefix = ["/usr/bin/sudo", "-n", "/usr/bin/env", "-i"] + [f"{k}={v}" for k, v in ENV.items()]
        run(prefix + BOX + ["/bin/true"])
    results = native_checks(prefix)
    require(before == {p: sha(p) for p in inputs}, "Checker inputs changed")
    require(hashes == {name: sha(Path(binaries[name])) for name in hashes}, "Checker binaries changed")
    receipt["additional_checks"] = dict(
        **results, architecture=platform.machine(), theorem_names=GOALS,
        proof_sha256=before[Path("proof.ndjson")], expanded_sha256=before[Path(EXPANDED)],
        challenge_sha256=before[Path("Challenge.ndjson")], tool_sha256=hashes,
        sources=json.loads((HERE / "sources.json").read_text()),
        adapter_sha256=before[Path("task/check.py")], seconds=round(time.monotonic()-start, 3))
    receipt["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
    dest = audit.RECEIPT
    pending = dest.with_suffix(".pending")
    pending.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    pending.replace(dest)
    print("All nine proof checks passed. Comparator matched", " and ".join(GOALS))


if __name__ == "__main__":
    main()
