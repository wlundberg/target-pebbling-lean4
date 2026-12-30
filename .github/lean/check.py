"""Strict adapter for each native checker, used by comparator inside its sandbox."""
import json
from pathlib import Path
import re
import resource
import subprocess
import sys

TASK = Path("/lab/task")
BIN = Path("/lab/lean/bin")
ENV = {"PATH": f"{BIN}:/usr/bin:/bin", "LEAN_ABORT_ON_PANIC": "1", "RUST_MIN_STACK": "67108864"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def validate_soulgem(lines, size):
    require(lines and lines[-1] == f"ACCEPT {size} BYTES {len(lines)-1} LINES",
            "Missing or inconsistent soulgem byte or line count")
    require(not any("UNPROVED" in line for line in lines), "UNPROVED declaration")
    require(all(line.startswith(("TRUE ", "# ")) for line in lines[:-1]), "Unrecognized soulgem output")


def check(kind, path):
    def run(*cmd, stdin=None):
        proc = subprocess.run(cmd, stdin=stdin, env=ENV, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=300)
        if proc.returncode:
            print(proc.stdout[-1000:])
            raise SystemExit(f"{kind} exit {proc.returncode}")
        return proc.stdout.splitlines()

    if kind == "nanoda":
        # Comparator supplies a file path and axiom policy in a JSON config.
        cfg = json.loads(path.read_bytes())
        policy = TASK / "nanoda.json"
        settings = json.loads(policy.read_bytes())
        require(settings["use_stdin"] and settings["unpermitted_axiom_hard_error"] and
                set(settings["permitted_axioms"]) == set(cfg["permitted_axioms"]) ==
                {"propext", "Quot.sound", "Classical.choice"}, "Wrong Nanoda axiom policy")
        resource.setrlimit(resource.RLIMIT_STACK, (67108864, resource.getrlimit(resource.RLIMIT_STACK)[1]))
        with Path(cfg["export_file_path"]).open("rb") as stream:
            lines = run(BIN / "nanoda_bin", policy, stdin=stream)
        require(any(re.fullmatch(r"Checked [1-9]\d* declarations with no errors\.?", s) for s in lines),
                "Missing Nanoda verification")
    elif kind == "lean4lean":
        lines = run(BIN / kind, "--config:recDepth=131072", "--import", path)
        require(any(re.fullmatch(r"checked [1-9]\d* declarations", s) for s in lines) and
                not any("found a problem" in s for s in lines), "Lean4Lean failed")
    elif kind in ("con-leche", "con-ron"):
        lines = run(BIN / kind, "--verified", "--jobs=2", path)
        require(any(re.fullmatch(kind + r": accepted [1-9]\d* declarations \(--verified\)", s)
                    for s in lines), f"Missing verified acceptance for {kind}")
    elif kind == "leanchecker-paranoid":
        lines = run(BIN / kind, "--from-export", path)
        require("Lean default kernel accepts the solution" in lines, "Hardened kernel failed")
    elif kind == "soulgem":
        with path.open("rb") as stream:
            lines = run(TASK / kind, stdin=stream)
        validate_soulgem(lines, path.stat().st_size)
    elif kind == "con-agua":
        lines = run(TASK / kind / "checker", path)
        require(lines == ["accept"], "Missing con-agua acceptance")
    elif kind == "doppio":
        lines = run(TASK / kind, path)
        require(lines == ["verdict 0"], "Missing Doppio acceptance")
    else:
        raise SystemExit("Unsupported checker")
    print(kind, lines[-1])


if __name__ == "__main__":
    check(sys.argv[1], Path(sys.argv[2]))
