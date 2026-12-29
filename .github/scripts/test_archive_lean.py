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
                      lean4lean_exit=0, nanoda_exit=0, leanchecker_paranoid_exit=0,
                      con_leche_exit=0, con_ron_exit=0, con_leche_mode="verified", con_ron_mode="verified")

        def download(fields, tampered=False):
            receipt = dict(external_checkers=fields, verified_at_utc="2026-12-29T14:59:00Z")
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w") as z:
                z.writestr("lean.json", json.dumps(receipt))
            blob = buf.getvalue()
            artifact = dict(name="lean-audit-1", id=33, expired=False, size_in_bytes=len(blob),
                            digest="sha256:" + hashlib.sha256(blob).hexdigest())
            responses = [json.dumps({"artifacts": [artifact]}), blob + (b"x" if tampered else b"")]
            with patch.object(subprocess, "check_output", side_effect=responses):
                return archive.download_audit(archive.outcome(event()))

        self.assertEqual(download(checks)["external_checkers"], checks)
        with self.assertRaises(ValueError):
            download(checks, tampered=True)
        for field in checks:
            invalid = 1 if field.endswith("_exit") else "trusted"
            with self.subTest(field=field), self.assertRaises(ValueError):
                download({**checks, field: invalid})
            with self.subTest(missing=field), self.assertRaises(ValueError):
                download({k: v for k, v in checks.items() if k != field})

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
            self.assertEqual(read("last-success.json"), archive.outcome(event()))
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
            archive.publish(remote, archive.outcome(event(3, None)), None)
            archive.publish(remote, archive.outcome(event(3, "failure")), None)
            archive.publish(remote, archive.outcome(event()), {"example": 1})
            self.assertEqual(read()["conclusion"], "failure")
            self.assertEqual(read("last-success.json"), retry)


if __name__ == "__main__":
    unittest.main()
