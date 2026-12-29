"""Exercise the publisher offline with a temporary local Git remote and fake API responses."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import archive_lean as archive


def event(number=1, conclusion="success", **overrides):
    repo = {"full_name": archive.REPO}
    status = "completed" if conclusion else "in_progress"
    run = dict(id=100 + number, run_number=number, run_attempt=1, status=status,
               conclusion=conclusion, path=".github/workflows/lean.yml", event="schedule",
               head_repository=repo, head_branch="main", head_sha="ab" * 20,
               updated_at="2026-12-29T15:00:00Z")
    return dict(repository=repo, action=status, workflow_run={**run, **overrides})


class ArchiveTests(unittest.TestCase):
    def test_only_trusted_replays(self):
        for kind in ("push", "workflow_dispatch", "schedule"):
            self.assertEqual(archive.outcome(event(event=kind))["event"], kind)
        for change in (dict(event="pull_request"), dict(head_branch="dev"),
                       dict(head_repository={"full_name": "fork/repo"}), dict(run_attempt=0),
                       dict(path=".github/workflows/verify.yml"), dict(status="queued")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                archive.outcome(event(**change))

    def test_receipt(self):
        checks = dict(ran_live=True, leanchecker_fresh_exit=0, leanexport_exit=0,
                      lean4lean_exit=0, nanoda_exit=0)
        receipt = dict(external_checkers=checks, verified_at_utc="2026-12-29T14:59:00Z")
        for exit_code, tampered in [(0, False), (0, True), (1, False)]:
            checks["nanoda_exit"] = exit_code
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w") as z:
                z.writestr("lean.json", json.dumps(receipt))
            blob = buf.getvalue()
            artifact = dict(name="lean-audit-1", id=33, expired=False, size_in_bytes=len(blob),
                            digest="sha256:" + hashlib.sha256(blob).hexdigest())
            responses = [json.dumps({"artifacts": [artifact]}), blob + (b"x" if tampered else b"")]
            with patch.object(subprocess, "check_output", side_effect=responses):
                run = archive.outcome(event())
                if exit_code or tampered:
                    with self.assertRaises(ValueError):
                        archive.download_audit(run)
                else:
                    self.assertEqual(archive.download_audit(run), receipt)

    @patch.dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_GLOBAL=os.devnull)
    def test_delayed_and_duplicate_events(self):
        with tempfile.TemporaryDirectory() as remote:
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=remote)

            def read(path="status.json"):
                return json.loads(git("show", archive.BRANCH + ":" + path))

            git("init", "--bare", "-q")
            pending = archive.outcome(event(2, None))
            failure = archive.outcome(event(2, "failure"))
            archive.publish(remote, pending, None)
            self.assertEqual(read(), pending)
            archive.publish(remote, failure, None)
            archive.publish(remote, archive.outcome(event()), {"example": 1})
            archive.publish(remote, archive.outcome(event(run_attempt=3)), {"example": 2})
            self.assertEqual(read(), failure)
            self.assertEqual(read("runs/101-1.json")["audit"], {"example": 1})
            self.assertIsNone(read("runs/102-1.json")["audit"])
            retry = archive.outcome(event(2, run_attempt=2))
            archive.publish(remote, retry, {"example": 3})
            tip = git("rev-parse", archive.BRANCH)
            archive.publish(remote, retry, {"example": 4})
            archive.publish(remote, pending, None)
            self.assertEqual(git("rev-parse", archive.BRANCH), tip)
            self.assertEqual(read(), retry)
            self.assertEqual(read("runs/102-2.json")["audit"], {"example": 3})


if __name__ == "__main__":
    unittest.main()
