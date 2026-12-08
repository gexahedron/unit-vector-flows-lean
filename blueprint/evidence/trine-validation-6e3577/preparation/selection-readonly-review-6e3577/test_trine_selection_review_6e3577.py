"""Selection identity/projection/census fixtures only; no network or Lean acceptance.

The common checker and original workflow files are separately pinned fixtures.
Tiny census ZIPs exercise only the additive boundary, never the full proof review.
The nine already-hosted transport fixtures are intentionally not repeated here.
"""
import base64
import copy
from datetime import datetime, timedelta, timezone
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import trine_selection_evidence_review_6e3577 as L

HERE = Path(__file__).resolve().parent
COMMON = HERE / "review_trine_evidence.py"
WORKFLOW_FIXTURE = HERE / "fixtures" / "original-proof-workflow.yml"


def encoded(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


def flat_for(context):
    execution = context["execution"]
    return {
        "repository": L.REPOSITORY, "source_commit": L.SOURCE,
        "run_id": L.PROOF_RUN, "run_attempt": L.PROOF_ATTEMPT, "job_id": L.PROOF_JOB,
        "run_status": context["run"]["status"], "run_conclusion": context["run"]["conclusion"],
        "job_conclusion": context["job"]["conclusion"],
        "artifact_sha256": context["artifact"]["digest"],
        "control_commit": execution["control_commit"], "control_blob_sha": execution["control_blob_sha"],
        "event_commit": execution["event_commit"], "workflow_ref": execution["workflow_ref"],
    }


def context_fixture():
    """Invented execution values for deterministic unit fixtures, never real evidence."""
    start = datetime(2026, 12, 8, 9, 0, 0, tzinfo=timezone.utc)
    def utc(value):
        return value.isoformat().replace("+00:00", "Z")
    steps = [
        {"name": name, "number": index + 1, "status": "completed", "conclusion": "success",
         "started_at": utc(start + timedelta(seconds=3 * index)),
         "completed_at": utc(start + timedelta(seconds=3 * index + 2))}
        for index, name in enumerate(L.REQUIRED_STEPS)
    ]
    run = {
        "id": L.PROOF_RUN, "run_attempt": L.PROOF_ATTEMPT, "head_sha": L.PROOF_HEAD,
        "head_branch": L.PROOF_BRANCH, "path": L.PROOF_WORKFLOW, "event": "pull_request",
        "status": "completed", "conclusion": "failure",
        "repository": {"full_name": L.REPOSITORY},
        "head_repository": {"full_name": L.REPOSITORY}, "pull_requests": [],
    }
    job = {
        "id": L.PROOF_JOB, "run_id": L.PROOF_RUN, "run_attempt": L.PROOF_ATTEMPT,
        "head_sha": L.PROOF_HEAD, "name": L.PROFILE,
        "status": "completed", "conclusion": "success", "steps": steps,
    }
    artifact = {
        "id": 7000001, "name": L.EVIDENCE_NAME, "size_in_bytes": 12345,
        "digest": "sha256:" + "c" * 64, "expired": False,
        "workflow_run": {"id": L.PROOF_RUN, "head_sha": L.PROOF_HEAD},
    }
    execution = {
        "repository": L.REPOSITORY, "control_path": L.PROOF_WORKFLOW,
        "control_commit": "a" * 40, "control_blob_sha": L.PROOF_WORKFLOW_BLOB,
        "control_sha256": L.PROOF_WORKFLOW_SHA256, "source_commit": L.SOURCE,
        "requested_source_commit": L.SOURCE, "event_commit": "b" * 40,
        "workflow_ref": L.REPOSITORY + "/" + L.PROOF_WORKFLOW + "@refs/pull/74/merge",
        "run_id": str(L.PROOF_RUN), "run_attempt": str(L.PROOF_ATTEMPT),
        "acceptance": "identity-only-no-proof-acceptance",
    }
    workflow = WORKFLOW_FIXTURE.read_bytes()
    context = {
        "schema": "trine-selection-readonly-external-context/v1",
        "repository": L.REPOSITORY, "source_commit": L.SOURCE,
        "authentication": {"source": "independent-github-api-and-completed-job-log",
                           "archive_fields_used_as_authority": False},
        "run": run, "job": job, "artifact": artifact, "execution": execution,
        "job_log": {"run_id": L.PROOF_RUN, "run_attempt": L.PROOF_ATTEMPT,
                    "job_id": L.PROOF_JOB, "bytes": 1, "sha256": "d" * 64},
        "workflow_contents": {
            "requested_ref": execution["control_commit"], "requested_path": L.PROOF_WORKFLOW,
            "api_url": L.API + "contents/" + L.PROOF_WORKFLOW + "?ref=" + execution["control_commit"],
            "response": {
                "path": L.PROOF_WORKFLOW, "type": "file", "sha": L.PROOF_WORKFLOW_BLOB,
                "encoding": "base64", "size": len(workflow),
                "content": base64.b64encode(workflow).decode(),
            },
        },
    }
    context["flat_context"] = flat_for(context)
    return context


def log_fixture(context, control_outputs=None, upload_outputs=None, echo_only=False):
    control = next(x for x in context["job"]["steps"] if x["name"] == L.CONTROL_STEP)
    upload = next(x for x in context["job"]["steps"] if x["name"] == L.UPLOAD_STEP)
    artifact = context["artifact"]
    identity = json.dumps(context["execution"], sort_keys=True)
    if control_outputs is None:
        control_outputs = [identity]
    if upload_outputs is None:
        upload_outputs = [
            "SHA256 digest of uploaded artifact zip is " + artifact["digest"][7:],
            f"Artifact {L.EVIDENCE_NAME} has been successfully uploaded! Final size is "
            f"{artifact['size_in_bytes']} bytes. Artifact ID is {artifact['id']}",
            f"Artifact download URL: https://github.com/{L.REPOSITORY}/actions/runs/"
            f"{L.PROOF_RUN}/artifacts/{artifact['id']}",
        ]
    rows = ["\ufeff2026-12-08T08:59:59.0000000Z Synthetic selected-job fixture"]
    def row(at, value):
        rows.append(at.replace("Z", ".5000000Z") + " " + value)
    row(control["started_at"], "##[group]Run mkdir -p .lean-ci/evidence-6e3577")
    # The exact control JSON also occurs in this command echo and must not count.
    row(control["started_at"], identity)
    row(control["started_at"], "##[endgroup]")
    for value in control_outputs:
        row(control["started_at"], value)
    row(upload["started_at"], "##[group]Run actions/upload-artifact@v4")
    if echo_only:
        for value in upload_outputs:
            row(upload["started_at"], value)
    row(upload["started_at"], "##[endgroup]")
    if not echo_only:
        for value in upload_outputs:
            row(upload["started_at"], value)
    row(upload["completed_at"], "##[group]Post job cleanup")
    row(upload["completed_at"], "##[endgroup]")
    data = ("\n".join(rows) + "\n").encode()
    context["job_log"]["bytes"] = len(data)
    context["job_log"]["sha256"] = L.sha(data)
    return data


def minimal_report(context):
    return encoded({
        "status": "evidence-integrity-and-executed-audit-pass",
        "profile": L.PROFILE, "source_commit": L.SOURCE,
        "run_id": L.PROOF_RUN, "run_attempt": L.PROOF_ATTEMPT,
        "run_conclusion": context["run"]["conclusion"], "job_conclusion": "success",
        "artifact_sha256": context["artifact"]["digest"],
        "control_commit": context["execution"]["control_commit"],
        "control_sha256": L.PROOF_WORKFLOW_SHA256,
    })


def census_archive(target, sources):
    shard = encoded({"source_commit": L.SOURCE, "inventory": "source-inputs", "sha256": sources})
    inventory = encoded({"files": {"source-inputs/part-0000.json": {
        "bytes": len(shard), "sha256": L.sha(shard)}}})
    with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        archive.writestr("source-inputs/part-0000.json", shard)
        archive.writestr("inventory.json", inventory)
    return target.read_bytes()


class SelectionBoundaryTests(unittest.TestCase):
    def test_fixture_pins_and_unfilled_context_are_exact(self):
        for path, name in ((COMMON, "review_trine_evidence.py"),
                           (WORKFLOW_FIXTURE, "original-proof-workflow.yml")):
            data = path.read_bytes()
            self.assertEqual((len(data), L.sha(data), L.blob_sha(data)),
                             (L.FILES[name]["bytes"], L.FILES[name]["sha256"], L.FILES[name]["git_blob"]))
        with patch.object(L, "api_open", side_effect=AssertionError("network forbidden")):
            with self.assertRaisesRegex(L.Refused, "Unfilled"):
                L.main()

    def test_selected_success_preserves_non_success_matrix_and_ignores_mutable_associations(self):
        context = context_fixture()
        flat = L.selection_projection(context)
        self.assertEqual(flat["run_conclusion"], "failure")
        self.assertEqual(flat["job_conclusion"], "success")
        fresh = copy.deepcopy(context["run"])
        fresh["pull_requests"] = [{"number": 999999}]
        L.compare_selection_run(fresh, context["run"])
        context["run"]["conclusion"] = "cancelled"
        context["flat_context"] = flat_for(context)
        self.assertEqual(L.selection_projection(context)["run_conclusion"], "cancelled")

    def test_historical_job_wrong_source_attempt_head_and_pending_run_are_rejected(self):
        mutations = (
            ("carried historical equation job", lambda c: c["job"].update(id=147269461726)),
            ("wrong job profile", lambda c: c["job"].update(name="equation-passage")),
            ("wrong job attempt", lambda c: c["job"].update(run_attempt=1)),
            ("wrong run attempt", lambda c: c["run"].update(run_attempt=1)),
            ("wrong source", lambda c: c.update(source_commit="e0c3591d69ed3b004d06b60526d035153b4f7655")),
            ("wrong head", lambda c: c["run"].update(head_sha="e" * 40)),
            ("pending run", lambda c: c["run"].update(status="in_progress", conclusion=None)),
            ("failed selected job", lambda c: c["job"].update(conclusion="failure")),
            ("wrong log job", lambda c: c["job_log"].update(job_id=147269461726)),
        )
        for label, mutation in mutations:
            with self.subTest(label=label):
                context = context_fixture()
                mutation(context)
                context["flat_context"] = flat_for(context)
                with self.assertRaises(L.Refused):
                    L.selection_projection(context)

    def test_old_artifact_wrong_attempt_source_digest_and_invented_flat_projection_are_rejected(self):
        mutations = (
            ("old suffix", lambda c: c["artifact"].update(name=L.EVIDENCE_NAME[:-1] + "1")),
            ("equation source", lambda c: c["artifact"].update(name=L.EVIDENCE_NAME.replace(L.SOURCE, "e0c3591d69ed3b004d06b60526d035153b4f7655"))),
            ("expired", lambda c: c["artifact"].update(expired=True)),
            ("wrong artifact head", lambda c: c["artifact"]["workflow_run"].update(head_sha="e" * 40)),
            ("bare API digest", lambda c: c["artifact"].update(digest="c" * 64)),
            ("invented overall success", lambda c: c["flat_context"].update(run_conclusion="success")),
            ("ZIP authority", lambda c: c["authentication"].update(archive_fields_used_as_authority=True)),
        )
        for label, mutation in mutations:
            with self.subTest(label=label):
                context = context_fixture()
                mutation(context)
                with self.assertRaises(L.Refused):
                    L.selection_projection(context)

    def test_fresh_reads_are_only_exact_run_job_and_evidence_artifact(self):
        context = context_fixture()
        responses = {
            f"actions/runs/{L.PROOF_RUN}/attempts/2": context["run"],
            f"actions/jobs/{L.PROOF_JOB}": context["job"],
            "actions/artifacts/7000001": context["artifact"],
        }
        seen = []
        def read(path):
            seen.append(path)
            return copy.deepcopy(responses[path])
        with patch.object(L, "api_json", side_effect=read):
            self.assertEqual(L.authenticate_selection_context(context), context["flat_context"])
        self.assertEqual(seen, list(responses))
        responses["actions/artifacts/7000001"] = dict(context["artifact"], digest="sha256:" + "e" * 64)
        with patch.object(L, "api_json", side_effect=read):
            with self.assertRaises(L.Refused):
                L.authenticate_selection_context(context)

    def test_exact_control_and_contents_at_actual_control_are_required(self):
        context = context_fixture()
        data = WORKFLOW_FIXTURE.read_bytes()
        self.assertEqual(L.verify_original_workflow_snapshot(context, data)["git_blob"],
                         L.PROOF_WORKFLOW_BLOB)
        for location, key, value in (
            ("execution", "source_commit", "e" * 40),
            ("execution", "control_sha256", "e" * 64),
            ("execution", "control_blob_sha", "e" * 40),
            ("execution", "run_attempt", "1"),
            ("workflow_contents", "requested_ref", "e" * 40),
        ):
            with self.subTest(key=key):
                changed = copy.deepcopy(context)
                changed[location][key] = value
                with self.assertRaises(L.Refused):
                    if location == "execution":
                        L.selection_projection(changed)
                    else:
                        L.verify_original_workflow_snapshot(changed, data)
        with self.assertRaises(L.Refused):
            L.verify_original_workflow_snapshot(context, data + b"\n")

    def test_actual_control_and_bare_digest_upload_bind_the_selected_job_log(self):
        context = context_fixture()
        log = log_fixture(context)
        self.assertTrue(log.startswith(b"\xef\xbb\xbf"))
        receipt = L.verify_selection_log(log, context)
        self.assertEqual(receipt["actual_upload_artifact"], context["artifact"]["id"])
        self.assertFalse(receipt["historical_equation_job_used"])
        with self.assertRaisesRegex(L.Refused, "differs"):
            L.verify_selection_log(log[3:], context)

    def test_missing_duplicate_echoed_or_wrong_step_control_and_upload_are_rejected(self):
        # Each altered synthetic log gets its own external hash; these cases
        # test the semantic step boundary rather than merely the byte hash.
        for label in ("missing control", "duplicate control", "wrong control",
                      "missing upload", "duplicate digest", "prefixed action digest",
                      "wrong artifact id", "echo only", "wrong upload step time"):
            with self.subTest(label=label):
                context = context_fixture()
                control = json.dumps(context["execution"], sort_keys=True)
                outputs = [
                    "SHA256 digest of uploaded artifact zip is " + "c" * 64,
                    f"Artifact {L.EVIDENCE_NAME} has been successfully uploaded! Final size is 12345 bytes. Artifact ID is 7000001",
                    f"Artifact download URL: https://github.com/{L.REPOSITORY}/actions/runs/{L.PROOF_RUN}/artifacts/7000001",
                ]
                controls = [control]
                if label == "missing control":
                    controls = []
                elif label == "duplicate control":
                    controls *= 2
                elif label == "wrong control":
                    wrong = dict(context["execution"], source_commit="e" * 40)
                    controls = [json.dumps(wrong)]
                elif label == "missing upload":
                    outputs = []
                elif label == "duplicate digest":
                    outputs.append(outputs[0])
                elif label == "prefixed action digest":
                    outputs[0] = outputs[0].replace(" is ", " is sha256:")
                elif label == "wrong artifact id":
                    outputs[1] = outputs[1].replace("7000001", "7000002")
                log = log_fixture(context, controls, outputs, echo_only=(label == "echo only"))
                if label == "wrong upload step time":
                    step = next(x for x in context["job"]["steps"] if x["name"] == L.UPLOAD_STEP)
                    step["started_at"] = "2026-12-08T09:10:00Z"
                    step["completed_at"] = "2026-12-08T09:10:02Z"
                with self.assertRaises(L.Refused):
                    L.verify_selection_log(log, context)

    def test_original_cli_has_selection_flat_context_and_no_recovery_log_or_checkpoint_flags(self):
        work = Path("/fixture")
        command = L.checker_command(work, work / "evidence.zip", work / "flat.json", work / "report.json")
        self.assertEqual(command[1:], [
            "/fixture/review_trine_evidence.py", "/fixture/evidence.zip",
            "--profile", "compactness-selection", "--context", "/fixture/flat.json",
            "--upstream-sources", "/fixture/compiler-source-map.json",
            "--output", "/fixture/report.json"])
        self.assertNotIn("--job-log", command)
        self.assertNotIn("Fetch and authenticate reviewed attempt-one checkpoint", L.REQUIRED_STEPS)
        context = context_fixture()
        report = L.js(minimal_report(context))
        L.verify_selection_report(report, context["flat_context"])
        report["run_conclusion"] = "success"
        with self.assertRaises(L.Refused):
            L.verify_selection_report(report, context["flat_context"])

    def test_supplemental_census_reopens_exact_frozen_reader_and_preserves_report(self):
        context = context_fixture()
        sources = {path: pin["sha256"] for path, pin in L.SUPPLEMENTAL_SOURCE_PINS.items()}
        self.assertGreater(len(sources), 0)
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "census-only.zip"
            data = census_archive(archive, sources)
            context["artifact"].update(size_in_bytes=len(data), digest="sha256:" + L.sha(data))
            context["flat_context"] = flat_for(context)
            report = minimal_report(context)
            receipt = L.supplemental_source_census(COMMON, archive, context, report)
            L.verify_supplemental_receipt(receipt, context, report)
            self.assertEqual(receipt["source_input_count"], len(sources))
            self.assertEqual(receipt["unchanged_checker_report"]["sha256"], L.sha(report))
            self.assertFalse(receipt["original_checker_report_modified"])
            self.assertFalse(receipt["recursive_completeness_claimed"])
            self.assertFalse(receipt["new_mathematical_acceptance"])

    def test_missing_conflicting_supplemental_input_wrong_archive_and_changed_reader_fail(self):
        all_sources = {path: pin["sha256"] for path, pin in L.SUPPLEMENTAL_SOURCE_PINS.items()}
        self.assertGreater(len(all_sources), 0)
        for label in ("missing", "conflicting", "wrong archive", "changed reader"):
            with self.subTest(label=label), tempfile.TemporaryDirectory() as directory:
                context = context_fixture()
                sources = dict(all_sources)
                first = next(iter(sources))
                if label == "missing":
                    sources.pop(first)
                elif label == "conflicting":
                    sources[first] = "e" * 64
                archive = Path(directory) / "census-only.zip"
                data = census_archive(archive, sources)
                context["artifact"].update(size_in_bytes=len(data), digest="sha256:" + L.sha(data))
                context["flat_context"] = flat_for(context)
                report = minimal_report(context)
                if label == "wrong archive":
                    context["artifact"]["digest"] = "sha256:" + "e" * 64
                    context["flat_context"] = flat_for(context)
                    report = minimal_report(context)
                common = COMMON
                if label == "changed reader":
                    common = Path(directory) / "changed-reader.py"
                    common.write_bytes(COMMON.read_bytes() + b"\n")
                with self.assertRaises(ValueError):
                    L.supplemental_source_census(common, archive, context, report)

    def test_supplemental_child_requires_token_free_environment_and_binds_unchanged_report(self):
        with patch.dict(os.environ, {"GH_TOKEN": "synthetic-forbidden-token"}, clear=True):
            with self.assertRaisesRegex(L.Refused, "credentials"):
                L.supplemental_entry_point(["common", "zip", "context", "report", "output"])
        context = context_fixture()
        sources = {path: pin["sha256"] for path, pin in L.SUPPLEMENTAL_SOURCE_PINS.items()}
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "census-only.zip"
            data = census_archive(archive, sources)
            context["artifact"].update(size_in_bytes=len(data), digest="sha256:" + L.sha(data))
            context["flat_context"] = flat_for(context)
            report = minimal_report(context)
            receipt = L.supplemental_source_census(COMMON, archive, context, report)
            with self.assertRaises(L.Refused):
                L.verify_supplemental_receipt(receipt, context, report + b"\n")


if __name__ == "__main__":
    unittest.main()
