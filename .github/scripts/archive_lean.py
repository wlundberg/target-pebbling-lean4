"""Archive replay data and refresh the README from successful main replays."""
from datetime import datetime, timezone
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


CHECKERS = {
    "Lean kernel": "leanchecker_fresh_exit",
    "Lean4Lean": "lean4lean_exit",
    "Nanoda": "nanoda_exit",
    "con-leche": "con_leche_exit",
    "con-ron": "con_ron_exit",
    "leanchecker-paranoid": "leanchecker_paranoid_exit",
    "con-agua": "con_agua_exit",
    "Doppio": "doppio_exit",
    "soulgem": "soulgem_exit",
}
START = "<!-- replay:start -->"
END = "<!-- replay:end -->"


def encoded(data):
    return json.dumps(data, indent=2, sort_keys=True) + "\n"


def result_lines(receipt):
    # Derive anchors from exactly the bytes saved in runs/, including any changes in length.
    keys = {*CHECKERS.values(), "comparator_exit", "soulgem_unproved", "negative_controls_passed"}
    checks = {}
    for number, line in enumerate(encoded(receipt).splitlines(), start=1):
        field = re.fullmatch(r'      "(\w+)": (.+?),?', line)
        if field and field[1] in keys:
            name, value = field.groups()
            expected = "true" if name == "negative_controls_passed" else "0"
            if name in checks or value != expected:
                raise ValueError(f"Ambiguous or unsuccessful result for {name}")
            checks[name] = {"line": number, "value": json.loads(value)}
    if checks.keys() != keys:
        raise ValueError("Incomplete proof results")
    return checks


def render_readme(text, run, revision):
    if text.count(START) != 1 or text.count(END) != 1:
        raise ValueError("Expected one generated verification section")
    before, rest = text.split(START)
    block, after = rest.split(END)
    base = f"https://github.com/{REPO}"
    number, attempt, sha = run["run_number"], run["run_attempt"], run["head_sha"]
    record = f"{base}/blob/{revision}/runs/{run['id']}-{attempt}.json"
    log = f"{base}/actions/runs/{run['id']}/attempts/{attempt}"
    verified = datetime.fromisoformat(run["verified_at_utc"].replace("Z", "+00:00"))
    day = verified.astimezone(timezone.utc).strftime("%d %B %Y").lstrip("0")

    def link(label, key):
        return f"[{label}]({record}#L{run['checks'][key]['line']})"

    # Preserve the authored tool links and descriptions. Fail closed if a row changes identity.
    rows = [line for line in block.splitlines() if re.match(r"^\| \d+ \|", line)]
    if len(rows) != len(CHECKERS):
        raise ValueError("Expected nine checker rows")
    rendered = [
        f"**All nine checks passed** on {day} in [run #{number}]({log}), attempt {attempt}, "
        f"for [commit `{sha[:7]}`]({base}/commit/{sha}). [Full verification record]({record})",
        "",
        f"| # | Checker | Role in verification | Run #{number} |",
        "| ---: | :--- | :--- | :--- |",
    ]
    for index, (name, key) in enumerate(CHECKERS.items(), start=1):
        row = rows[index - 1]
        if not row.startswith(f"| {index} | [{name}](") or row.count("|") != 5:
            raise ValueError(f"Unexpected checker row {index}")
        rendered.append(row.rsplit("|", 2)[0] + "| " + link("Passed", key) + " |")
    rendered.extend(["", "Lean comparator " + link("matched both statements", "comparator_exit")
                     + " and the " + link("rejection tests passed", "negative_controls_passed") + "."])
    return before + START + "\n\n" + "\n".join(rendered) + "\n\n" + END + after


def commit(git, message):
    git("-c", "user.name=github-actions[bot]", "-c",
        "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit", "-qm", message)


def update_readme(root, git, run, revision):
    git("fetch", "--quiet", "--depth=1", "origin", "refs/heads/main")
    git("checkout", "-q", "--detach", "FETCH_HEAD")
    # Fetch main first so a racing publisher cannot overwrite a newer verified result.
    git("fetch", "--quiet", "--depth=1", "origin", f"refs/heads/{BRANCH}")
    if json.loads(git("show", "FETCH_HEAD:last-success.json")) != run:
        return
    readme = root / "README.md"
    manifest = root / "SHA256SUMS"
    if readme.is_symlink() or manifest.is_symlink():
        raise ValueError("Expected regular release files")
    old = readme.read_bytes()
    text = old.decode("utf-8")
    # Reuse the original immutable permalink on duplicate deliveries, even after a later failure.
    existing = re.search(r"/blob/([0-9a-f]{40})/runs/" + str(run["id"]) + "-"
                         + str(run["run_attempt"]) + r"\.json\)", text)
    if existing:
        revision = existing[1]
    new = render_readme(text, run, revision).encode("utf-8")
    if new == old:
        return
    hashes = manifest.read_text(encoding="utf-8")
    old_line = hashlib.sha256(old).hexdigest() + "  README.md\n"
    if hashes.splitlines(keepends=True).count(old_line) != 1:
        raise ValueError("README checksum mismatch")
    readme.write_bytes(new)
    manifest.write_text(hashes.replace(old_line, hashlib.sha256(new).hexdigest() + "  README.md\n"),
                        encoding="utf-8")
    git("add", "--", "README.md", "SHA256SUMS")
    commit(git, f"Update verification results for run #{run['run_number']} attempt {run['run_attempt']}")
    git("push", "origin", "HEAD:refs/heads/main")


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
                path.write_text(encoded(data), encoding="utf-8")
                git("add", "--", path.relative_to(root))

            status = root / "status.json"
            if not status.exists() or order(run) > order(json.loads(status.read_text())):
                save(status, run)
            # Save each attempt once. Only a successful full audit can refresh both tables.
            current = None
            if run["status"] == "completed":
                records = root / "runs"
                records.mkdir(exist_ok=True)
                path = records / f"{run['id']}-{run['run_attempt']}.json"
                if not path.exists():
                    save(path, {"run": run, "audit": audit})
                if run["conclusion"] == "success" and audit:
                    verified = root / "last-success.json"
                    previous = json.loads(verified.read_text()) if verified.exists() else None
                    if not previous or order(run) > order(previous):
                        current = dict(run)
                        if "additional_checks" in audit:
                            current["checks"] = result_lines(json.loads(path.read_text()))
                        save(verified, current)
                    elif order(run) == order(previous) and run["id"] == previous["id"]:
                        # Recover if the archive push succeeded but the main push failed.
                        current = previous
            try:
                if git("diff", "--cached", "--name-only"):
                    commit(git, f"Lean replay #{run['run_number']} attempt {run['run_attempt']} "
                           f"({run['conclusion'] or run['status']})")
                    git("push", "origin", f"HEAD:refs/heads/{BRANCH}")
                if current and "checks" in current:
                    update_readme(root, git, current, git("rev-parse", "HEAD").decode().strip())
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
