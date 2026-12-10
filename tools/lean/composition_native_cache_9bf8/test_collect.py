#!/usr/bin/env python3
"""Offline rejection and stream-integrity checks for the fixed cache transport."""
import copy
import hashlib
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import collect as c


class CollectorGuards(unittest.TestCase):
    def provider(self):
        run = {"id": c.RUN, "run_attempt": 1, "head_sha": c.SOURCE,
               "head_branch": c.DONOR_BRANCH, "repository": {"full_name": c.REPO},
               "head_repository": {"full_name": c.REPO}, "event": "workflow_dispatch",
               "path": ".github/workflows/lean-ci.yml", "status": "completed"}
        jobs = {"total_count": 1, "jobs": [{"id": c.JOB, "name": "lean",
                "run_id": c.RUN, "status": "completed"}]}
        artifact = {"id": c.ARTIFACT, "expired": False, "name": "lean-checkpoint-1",
                    "size_in_bytes": c.ZIP_BYTES, "digest": "sha256:" + c.ZIP_SHA,
                    "workflow_run": {"id": c.RUN, "head_sha": c.SOURCE}}
        log = "git log -1 --format=%H\n" + c.SOURCE + "\n" + json.dumps({
            "archive": "/repo/.lean-ci/checkpoint.tar.gz", "sha256": c.INNER_SHA,
            "bytes": c.INNER_BYTES, "files": c.MEMBERS}) + "\n" + \
            "SHA256 digest of uploaded artifact zip is " + c.ZIP_SHA
        return run, jobs, artifact, log

    def test_exact_provider_and_wrong_attempt(self):
        values = self.provider()
        c.verify_provider(*values)
        values[0]["run_attempt"] = 2
        with self.assertRaises(ValueError):
            c.verify_provider(*values)

    def test_wrong_job_or_cross_run_artifact_rejected(self):
        for field in ("job", "artifact"):
            run, jobs, artifact, log = self.provider()
            if field == "job":
                jobs["jobs"][0]["id"] += 1
            else:
                artifact["workflow_run"]["id"] += 1
            with self.assertRaises(ValueError):
                c.verify_provider(run, jobs, artifact, log)

    def test_transcript_digest_must_match_api_pin(self):
        run, jobs, artifact, log = self.provider()
        with self.assertRaises(ValueError):
            c.verify_provider(run, jobs, artifact, log.replace(c.INNER_SHA, "a" * 64))

    def test_paths_and_recipe_references_are_bounded(self):
        for name in ("../secret", "/secret", "cache//x", "cache/../x", "cache\\x"):
            with self.assertRaises(ValueError):
                c.safe_name(name)
        recipe = self.recipe()
        self.assertEqual(len(c.recipe_artifacts(recipe)), 7)
        recipe["data"]["c"] = "../unlisted.c"
        with self.assertRaises(ValueError):
            c.recipe_artifacts(recipe)

    @staticmethod
    def recipe():
        names = [f"{i:016x}" + suffix for i, suffix in enumerate((*c.FACETS, ".c"), 1)]
        return {"service": None, "schemaVersion": "2026-02-25", "data": {
            "o": names[:3], "i": names[3], "r": names[4], "rs": names[5],
            "c": names[6], "m": True}}

    def fixture(self, directory, corrupt=False):
        identity = {"test": "identity"}
        recipe = self.recipe()
        module = "JainFirst.Test.OriginalCarrier"
        members = {c.PREFIX + "artifacts/" + name: b"native test facet\n"
                   for name in c.recipe_artifacts(recipe)}
        members[c.PREFIX + "artifacts/" + recipe["data"]["i"]] = c.encode({"module": module})
        members[c.PREFIX + "outputs/jain_first/" + "a" * 16 + ".json"] = c.encode(recipe)
        members[c.PREFIX + "artifacts/" + "b" * 16 + ".ilean"] = c.encode({"module": "Mathlib.Other"})
        marker = {"schema": "jain-lean-checkpoint-v1", "identity": identity,
                  "source_commit": c.SOURCE, "acceptance": "cache-and-progress-only",
                  "producer": {"GITHUB_REPOSITORY": c.REPO, "GITHUB_RUN_ID": str(c.RUN),
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": c.SOURCE,
                    "GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_SHA": c.SOURCE},
                  "files_sha256": {k: hashlib.sha256(v).hexdigest() for k, v in members.items()}}
        if corrupt:
            marker["files_sha256"][next(iter(members))] = "0" * 64
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w:gz") as tar:
            for name, value in [("checkpoint.json", c.encode(marker)), *members.items()]:
                info = tarfile.TarInfo(name)
                info.size = len(value)
                tar.addfile(info, io.BytesIO(value))
        inner = data.getvalue()
        sha = hashlib.sha256(inner).hexdigest()
        outer = directory / "fixture.zip"
        with zipfile.ZipFile(outer, "w") as archive:
            archive.writestr("checkpoint.tar.gz", inner)
            archive.writestr("checkpoint.sha256", sha + "  checkpoint.tar.gz\n")
        allow = {module: {"service": "jain_first", "source_git_blob": "1" * 40}}
        return outer, identity, allow, sha, len(inner), len(members)

    def test_two_pass_selection_retains_complete_recipe_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            outer, identity, allow, sha, size, count = self.fixture(directory)
            output = directory / "selected"
            output.mkdir()
            with patch.multiple(c, INNER_SHA=sha, INNER_BYTES=size, MEMBERS=count):
                result = c.select_candidates(outer, identity, allow, output)
            self.assertEqual(result["selected_modules"], list(allow))
            self.assertEqual(len(result["members"]), 8)
            self.assertEqual(result["archive_verified_passes"], 2)
            self.assertFalse(any("bbbbbbbbbbbbbbbb" in x for x in result["members"]))

    def test_authenticated_marker_does_not_excuse_wrong_selected_hash(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            outer, identity, allow, sha, size, count = self.fixture(directory, corrupt=True)
            output = directory / "selected"
            output.mkdir()
            with patch.multiple(c, INNER_SHA=sha, INNER_BYTES=size, MEMBERS=count):
                with self.assertRaises(ValueError):
                    c.select_candidates(outer, identity, allow, output)


if __name__ == "__main__":
    unittest.main(verbosity=2)
