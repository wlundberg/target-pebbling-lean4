"""Publish replay data on a separate, fast-forward-only branch."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

REPO = "wlundberg/target-pebbling-lean4"
BRANCH = "verification-history"
# Exact workflow at 3ceb829, for delayed completions and reruns of the six-check version.
SIX_CHECK_WORKFLOW_SHA256 = "68158286d337b7c6370858109ee85d44f7803e58f6913f9b214d57abab4a4f21"


def outcome(event):
    run = event["workflow_run"]
    if (event["repository"]["full_name"] != REPO or run["head_repository"]["full_name"] != REPO
            or run["head_branch"] != "main" or run["path"] != ".github/workflows/lean.yml"
            or not re.fullmatch(r"[0-9a-f]{40}", str(run.get("head_sha", "")))
            or run["event"] not in ("push", "workflow_dispatch", "schedule")
            or event["action"] not in ("in_progress", "completed")):
        raise ValueError("Not a trusted main replay")
    result = {k: run[k] for k in ("id", "run_number", "run_attempt", "event", "head_sha",
                                  "status", "conclusion", "updated_at")}
    if result["status"] != event["action"] or not all(
            type(run[k]) is int and run[k] > 0 for k in ("id", "run_number", "run_attempt")):
        raise ValueError("Invalid run metadata")
    return result


def validate_additional_checks(audit, run):
    if "additional_checks" not in audit:
        # Only the immutable workflow at the triggering commit can justify an older format.
        path = f"repos/{REPO}/contents/.github/workflows/lean.yml?ref={run['head_sha']}"
        workflow = subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", path])
        if hashlib.sha256(workflow).hexdigest() != SIX_CHECK_WORKFLOW_SHA256:
            raise ValueError("Missing native proof checks")
        return

    checks = audit["additional_checks"]
    zeros = ("comparator_exit", "con_agua_exit", "doppio_exit", "soulgem_exit", "soulgem_unproved")
    digests = ("proof_sha256", "challenge_sha256", "expanded_sha256")
    if (not isinstance(checks, dict) or checks.get("architecture") != "x86_64" or
            checks.get("theorem_names") != ["GP.Game.example92", "GP.Game.refutation"] or
            checks.get("negative_controls_passed") is not True or
            any(type(checks.get(k)) is not int or checks[k] != 0 for k in zeros) or
            any(not isinstance(checks.get(k), str) or not re.fullmatch("[0-9a-f]{64}", checks[k])
                for k in digests) or
            checks["proof_sha256"] != audit["external_checkers"].get("uncompressed_sha256")):
        raise ValueError("Invalid native proof checks")


def download_audit(run):
    def api(path):
        return subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{path}"])

    name = f"lean-audit-{run['run_attempt']}"
    data = api(f"runs/{run['id']}/artifacts?name={name}")
    artifact, = json.loads(data)["artifacts"]
    if artifact["name"] != name or artifact["expired"] or artifact["size_in_bytes"] > 1_000_000:
        raise ValueError("Invalid audit artifact")
    blob = api(f"artifacts/{artifact['id']}/zip")
    if artifact["digest"] != "sha256:" + hashlib.sha256(blob).hexdigest():
        raise ValueError("Audit artifact digest mismatch")
    # Read a single bounded JSON document in memory. Never extract or execute files.
    with zipfile.ZipFile(io.BytesIO(blob)) as archive:
        entry, = archive.infolist()
        if entry.filename != "lean.json" or entry.file_size > 1_000_000:
            raise ValueError("Unexpected audit archive")
        audit = json.loads(archive.read(entry))
    checks = audit["external_checkers"]
    exits = ("leanchecker_fresh_exit", "leanexport_exit", "lean4lean_exit", "nanoda_exit",
             "con_leche_exit", "con_ron_exit", "leanchecker_paranoid_exit")
    if (checks.get("ran_live") is not True or
            checks.get("con_leche_mode") != "verified" or checks.get("con_ron_mode") != "verified" or
            any(type(checks.get(k)) is not int or checks[k] != 0 for k in exits)):
        raise ValueError("Missing successful proof checks")
    validate_additional_checks(audit, run)
    return audit


def order(run):
    return run["run_number"], run["run_attempt"], run["status"] == "completed"


def publish(remote, run, audit):
    # A slow finish or a re-run of an older commit must never replace a newer outcome.
    # Retry a concurrent push against the new tip without ever force-pushing.
    for attempt in range(3):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                return subprocess.check_output(["git", "-c", "credential.helper=",
                    "-c", "credential.helper=!gh auth git-credential", *args], cwd=root)

            git("init", "-q", "-b", BRANCH)
            git("remote", "add", "origin", remote)
            if git("ls-remote", "--heads", "origin", f"refs/heads/{BRANCH}"):
                git("fetch", "--quiet", "--depth=1", "origin", f"refs/heads/{BRANCH}")
                git("checkout", "-q", "--detach", "FETCH_HEAD")

            def save(path, data):
                path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                git("add", "--", path.relative_to(root))

            status = root / "status.json"
            if not status.exists() or order(run) > order(json.loads(status.read_text())):
                save(status, run)
            # Keep the last verified revision available even after a later attempt or log expiry.
            if run["status"] == "completed" and run["conclusion"] == "success" and audit:
                verified = root / "last-success.json"
                if not verified.exists() or order(run) > order(json.loads(verified.read_text())):
                    save(verified, run)
            if run["status"] == "completed":
                records = root / "runs"
                records.mkdir(exist_ok=True)
                path = records / f"{run['id']}-{run['run_attempt']}.json"
                if not path.exists():
                    save(path, {"run": run, "audit": audit})
            if not git("diff", "--cached", "--name-only"):
                return
            message = f"Lean replay #{run['run_number']} attempt {run['run_attempt']} ({run['conclusion'] or run['status']})"
            git("-c", "user.name=github-actions[bot]", "-c",
                "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit", "-qm", message)
            try:
                git("push", "origin", f"HEAD:refs/heads/{BRANCH}")
                return
            except subprocess.CalledProcessError:
                if attempt == 2:
                    raise


if __name__ == "__main__":
    result = outcome(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text()))
    receipt = None
    if result["status"] == "completed" and result["conclusion"] == "success":
        receipt = download_audit(result)
        result["verified_at_utc"] = receipt["verified_at_utc"]
    publish(f"https://github.com/{REPO}.git", result, receipt)
