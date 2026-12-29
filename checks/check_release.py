"""Check the distributed files, verification record and finite witnesses offline.

Python 3.10+ standard library. Run verify_lean.py for a new proof replay.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_files():
    sums = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(name not in sums and path.resolve().is_relative_to(ROOT),
                f"Invalid manifest entry for {name}")
        require(path.is_file() and not path.is_symlink(), f"Missing or linked file: {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"File changed: {name}")
        sums[name] = digest
    return sums


def verify_tracked(sums):
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    tracked = set(files.decode("utf-8").split("\0")[:-1]) - {"SHA256SUMS"}
    require(tracked == sums.keys(),
            f"Missing from SHA256SUMS: {sorted(tracked - sums.keys())}. "
            f"Unexpected entries: {sorted(sums.keys() - tracked)}.")


def verify_record(sums):
    record = json.loads((ROOT / "verification/lean.json").read_text(encoding="utf-8"))
    inputs = record["sha256"]
    modules = {p.stem for p in (ROOT / "Proofs").glob("*.lean")}
    expected = {"lakefile.toml", "lake-manifest.json", "lean-toolchain", "checks/nanoda.json",
                "checks/verify_lean.py", "checks/TargetPebblingAudit.lean"}
    expected.update(f"Proofs/{name}.lean" for name in modules)
    require(set(inputs) == expected and all(sums.get(k) == v for k, v in inputs.items()),
            "Proof inputs differ from the verification record")
    order = record["compile_order"]
    require(set(order) == modules and len(order) == len(modules) == record["proof_modules"] == 50
            and order[-1] == "PTarget", "Unexpected compilation order or module set")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    require(record["package_revisions"] == {p["name"]: p["rev"] for p in manifest["packages"]},
            "Recorded package revisions differ from the Lake manifest")
    names = record["audited_declarations"]
    declarations = record["declaration_modules"]
    require(len(names) == len(set(names)) == record["audited_endpoints"] == 266 and
            set(names) == set(record["axioms"]) == set(declarations) and
            set(declarations.values()) <= modules, "Incomplete theorem inventory")
    for theorem in ("GP.Game.refutation", "GP.Game.example92", "GP.Game.extremal_lower"):
        require(declarations.get(theorem) == "PTarget", f"Missing conclusion: {theorem}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    require(set().union(*record["axioms"].values()) == set(record["axioms_union"])
            == set(record["allowed_axioms"]) == allowed, "Unexpected axioms")
    checks = record["external_checkers"]
    require(checks["ran_live"] and checks["replay"] == "PTarget --fresh"
            and checks["exported_endpoints"] == len(names)
            and checks["con_leche_mode"] == checks["con_ron_mode"] == "verified"
            and all(checks[c + "_exit"] == 0 for c in
                    ("leanchecker_fresh", "leanexport", "lean4lean", "nanoda",
                     "con_leche", "con_ron", "leanchecker_paranoid"))
            and record["escape_hits"] == record["lean_warnings"] == 0, "Incomplete audit")
    return len(modules), len(names)


def verify_graphs():
    def run(script):
        return json.loads(subprocess.check_output(
            [sys.executable, "-B", ROOT / "checks" / script], cwd=ROOT, text=True))

    graphs = run("check_graphs.py")
    graphs["graphs"].append(run("check_grid.py"))
    expected = json.loads((ROOT / "verification/graphs.json").read_text(encoding="utf-8"))
    require(graphs == expected and graphs["graph_json_match"], "Graph record mismatch")
    require([g["order"] for g in graphs["graphs"]] == [914, 854, 518, 92],
            "Unexpected graph sizes")
    for g in graphs["graphs"]:
        print(f'{g["order"]:3} vertices   {g["edges"]:5} edges   '
              f'diameter {g["diameter"]}   stacked <= {g["upper"]}   split >= {g["lower"]}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-tracked", action="store_true",
                        help="Require a checksum for every other file tracked by Git.")
    args = parser.parse_args()
    sums = verify_files()
    if args.check_tracked:
        verify_tracked(sums)
    modules, theorems = verify_record(sums)
    print(f"Verified {len(sums)} hashes and the record for {modules} modules, {theorems} theorems.")
    verify_graphs()
    print("All four finite checks passed. This command does not replay Lean.")


if __name__ == "__main__":
    main()
