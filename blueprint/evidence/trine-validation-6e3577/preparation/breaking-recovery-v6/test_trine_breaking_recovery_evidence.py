"""Synthetic rejection fixtures for the additive recovery checker.

No Lean compiler is run and no fixture is mathematical evidence. The hosted test
setup must fetch the exact reviewed helper/workflow into fixtures/ alongside the
two unchanged frozen checkers; absent or changed fixtures fail, never skip.
"""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import review_trine_breaking_recovery_evidence as R

STAMP = "2026-12-08T08:00:00.0000000Z "
FINAL_STAMP = "2026-12-08T08:00:10.5000000Z "
TEST_CONTROL = "1" * 40
TEST_HEAD = "2" * 40
TEST_TAG_INC = "6e3577:123:2:incremental:" + "a" * 32
TEST_TAG_FRESH = "6e3577:123:2:fresh:" + "b" * 32
TEST_KEY = R.OWNED_CACHE_PREFIX + "123-1"


def encoded(value):
    return json.dumps(value, sort_keys=True).encode()


def emitted(value):
    stamp = FINAL_STAMP if value.get("schema") == R.FINAL_SCHEMA else STAMP
    return stamp + json.dumps(value, sort_keys=True) + "\n"


def fixture_parts():
    identity = {
        "schema": R.IDENTITY_SCHEMA, "repository": R.REPOSITORY,
        "run_id": "123", "run_attempt": "2", "source_commit": R.SOURCE,
        "comparison_base": R.BASE, "source_pins": dict(R.SOURCE_PINS),
        "helper_sha256": R.HELPER_SHA256, "control_commit": TEST_CONTROL,
        "control_path": R.WORKFLOW, "control_blob": R.WORKFLOW_BLOB,
        "control_sha256": R.WORKFLOW_SHA256, "event_commit": TEST_CONTROL,
        "workflow_ref": R.REPOSITORY + "/" + R.WORKFLOW + "@refs/pull/999/merge",
        "boot_id": "aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee",
        "started_unix": 1000, "started_monotonic": 100,
        "compile_deadline_monotonic": 15400, "compile_budget_seconds": 15300,
        "acceptance": "identity-only-no-proof-acceptance",
    }
    inc = {
        "schema": "trine-bounded-process/v2", "source_commit": R.SOURCE,
        "run_id": "123", "run_attempt": "2", "phase": "incremental",
        "tag": TEST_TAG_INC,
        "argv": ["/usr/bin/python3", "/runner/_temp/trine-breaking-recovery-6e3577.py",
                 "child", "incremental"],
        "budget_seconds": 13500, "started_unix": 1001, "started_monotonic": 101,
        "status": "completed", "acceptance": "none", "quiescent": True,
        "leader": {"pid": 111, "start_ticks": 10001, "state": "R", "uids": [1001] * 4},
        "cleanup_signals": [], "exit_code": 0, "budget_exhausted": False,
        "orphaned_after_zero_exit": False, "finished_unix": 1002,
        "process_baseline": {"schema": "trine-process-baseline/v1", "uid": 1001,
                             "captured_monotonic": 100.5, "identities": {"77": 7001}},
        "process_scan_observations": {},
    }
    fresh = dict(inc, phase="fresh", tag=TEST_TAG_FRESH, started_unix=1003,
                 started_monotonic=103, budget_seconds=15297, finished_unix=1004,
                 argv=["lake", "env", *inc["argv"][:2], "child", "fresh"],
                 leader={"pid": 112, "start_ticks": 10002, "state": "R", "uids": [1001] * 4},
                 process_baseline={"schema": "trine-process-baseline/v1", "uid": 1001,
                                   "captured_monotonic": 102.5, "identities": {"77": 7001}},
                 process_scan_observations={})
    borrowed = {
        "schema": "trine-original-borrowed-links/v1", "source_commit": R.SOURCE,
        "helper_sha256": R.HELPER_SHA256, "tag": TEST_TAG_FRESH,
        "fresh": "/checkout/.lean-ci/runs/123/strict",
        "built": "/checkout/.lake/build/lib/lean",
        "entries": [{"relative": "JainFirst/Existing.olean",
                     "source": "/checkout/.lake/build/lib/lean/JainFirst/Existing.olean",
                     "device": 1, "inode": 12345}], "entries_count": 1,
        "origin": "exact paths returned by unchanged original seed_namespace",
    }
    quiescence = {
        "schema": R.QUIESCENCE_SCHEMA, "source_commit": R.SOURCE, "quiescent": True,
        "acceptance": "none",
        "phases": {"incremental": {"tag": TEST_TAG_INC, "signals": [],
                                     "process_baseline": copy.deepcopy(inc["process_baseline"]),
                                     "process_scan_observations": {}},
                   "fresh": {"tag": TEST_TAG_FRESH, "signals": [],
                             "process_baseline": copy.deepcopy(fresh["process_baseline"]),
                             "process_scan_observations": {}}},
        "borrowed_links": {"removed": 0, "inventory_sha256": R.sha(encoded(borrowed))},
        "observed_unix": 1005,
    }
    tests = {"schema": R.SELF_TEST_SCHEMA, "checks": R.SELF_TEST_CHECKS[:],
             "status": "passed", "scope": "process supervisor only; no Lean proof acceptance"}
    final = {
        "schema": R.FINAL_SCHEMA, "source_commit": R.SOURCE,
        "status": "fresh-compiler-pass-independent-review-required", "reasons": [],
        "checkpoint_artifact_id": "1002", "checkpoint_artifact_digest": "d" * 64,
        "evidence_artifact_id": "1001", "evidence_artifact_digest": "c" * 64,
        "acceptance": "none",
        "requirement": "Independent actual-origin audit and original-contract review still required; no blueprint status change.",
    }
    return identity, inc, fresh, borrowed, quiescence, tests, final


def context_and_log(parts=None):
    parts = fixture_parts() if parts is None else parts
    identity, inc, fresh, borrowed, q, tests, final = parts
    log = (emitted(identity) + emitted(tests)
           + STAMP + "Cache restored from key: " + TEST_KEY + "\n"
           + emitted(q)
           + '2026-12-08T08:00:10.0000000Z ##[group]Run python3 "$HELPER_PATH" final\n'
           + '2026-12-08T08:00:10.1000000Z python3 "$HELPER_PATH" final\n'
           + "2026-12-08T08:00:10.2000000Z ##[endgroup]\n"
           + emitted(final)).encode()
    context = {
        "schema": "trine-breaking-recovery-external-context/v1",
        "repository": R.REPOSITORY, "source_commit": R.SOURCE,
        "authentication": {"source": "independent-github-api-and-completed-job-log",
                           "archive_fields_used_as_authority": False},
        "run": {"id": 123, "run_attempt": 2, "status": "completed", "conclusion": "success",
                "repository": {"full_name": R.REPOSITORY},
                "head_repository": {"full_name": R.REPOSITORY}, "event": "pull_request",
                "path": R.WORKFLOW, "head_branch": R.BRANCH, "head_sha": TEST_HEAD},
        "job": {"id": 456, "run_id": 123, "run_attempt": 2, "head_sha": TEST_HEAD,
                "name": "recover", "status": "completed", "conclusion": "success",
                "steps": [{"name": name, "number": i + 1, "status": "completed",
                           "conclusion": "success",
                           "started_at": "2026-12-08T08:00:10Z",
                           "completed_at": "2026-12-08T08:00:11Z"}
                          for i, name in enumerate(R.REQUIRED_STEPS)]},
        "execution": {"control_commit": TEST_CONTROL, "event_commit": TEST_CONTROL,
                      "pull_request": 999, "workflow_ref": identity["workflow_ref"],
                      "workflow_blob": R.WORKFLOW_BLOB, "workflow_sha256": R.WORKFLOW_SHA256,
                      "helper_blob": R.HELPER_BLOB, "helper_sha256": R.HELPER_SHA256},
        "job_log": {"job_id": 456, "run_id": 123, "run_attempt": 2,
                    "bytes": len(log), "sha256": R.sha(log)},
        "artifacts": {
            "evidence": {"id": 1001, "name": "trine-breaking-recovery-evidence-" + R.SOURCE + "-2",
                         "expired": False, "size_in_bytes": 1234, "digest": "sha256:" + "c" * 64,
                         "workflow_run": {"id": 123, "head_sha": TEST_HEAD}},
            "checkpoint": {"id": 1002, "name": "lean-checkpoint-2", "expired": False,
                           "size_in_bytes": 3 * 1024**3, "digest": "sha256:" + "d" * 64,
                           "workflow_run": {"id": 123, "head_sha": TEST_HEAD}},
        },
        "bootstrap": {"kind": "actions-cache", "matched_key": TEST_KEY},
    }
    return context, log


def bind_log(context, log):
    context["job_log"]["bytes"] = len(log)
    context["job_log"]["sha256"] = R.sha(log)


class MemoryEvidence:
    """Receipt fixture only; this intentionally cannot produce a full proof report."""
    def __init__(self, parts=None):
        identity, inc, fresh, borrowed, q, tests, final = fixture_parts() if parts is None else parts
        root = Path(__file__).resolve().parent / "fixtures"
        self.data = {
            R.RECOVERY + "identity.json": encoded(identity),
            R.RECOVERY + "incremental.json": encoded(inc),
            R.RECOVERY + "fresh.json": encoded(fresh),
            R.RECOVERY + "borrowed-links.json": encoded(borrowed),
            R.RECOVERY + "quiescence.json": encoded(q),
            R.RECOVERY + "self-tests.json": encoded(tests),
            R.RECOVERY + "bootstrap.json": encoded({
                "source_commit": R.SOURCE, "kind": "actions-cache",
                "matched_key": TEST_KEY, "acceptance": "dependency-progress-only",
                "producer_not_inferred": True}),
            R.RECOVERY + "executed-workflow.yml": (root / "recovery-workflow.yml").read_bytes(),
            R.RECOVERY + "supervisor.py": (root / "recovery-supervisor.py").read_bytes(),
            "producer.json": encoded({
                "source_commit": R.SOURCE, "checkpoint_pin": R.B.CHECKPOINT_PIN,
                "producer": {"GITHUB_REPOSITORY": R.REPOSITORY, "GITHUB_RUN_ID": "123",
                             "GITHUB_RUN_ATTEMPT": "2", "GITHUB_SHA": TEST_CONTROL,
                             "GITHUB_WORKFLOW_REF": identity["workflow_ref"]},
                "acceptance": "compiler-evidence-only-independent-contract-and-audit-review-required"}),
        }
        self.members = dict.fromkeys(self.data)

    def read(self, name):
        return self.data[name]

    def json(self, name):
        return R.js(self.read(name))

    def set_json(self, name, value):
        self.data[name] = encoded(value)
        self.members[name] = None


class ContextRejectionTests(unittest.TestCase):
    def test_synthetic_completed_context_and_postupload_final_gate(self):
        context, log = context_and_log()
        verified = R.external_context(context, log)
        self.assertEqual(verified["run_id"], 123)
        self.assertEqual(verified["final"]["evidence_artifact_id"], "1001")

    def test_changed_external_identity_or_success_is_rejected(self):
        original, log = context_and_log()
        changes = [
            (("repository",), "foreign/repo"),
            (("source_commit",), "0" * 40),
            (("authentication", "archive_fields_used_as_authority"), True),
            (("run", "conclusion"), "cancelled"),
            (("run", "status"), "in_progress"),
            (("run", "event"), "push"),
            (("run", "head_branch"), "foreign-branch"),
            (("run", "path"), ".github/workflows/other.yml"),
            (("run", "head_repository", "full_name"), "foreign/repo"),
            (("job", "run_id"), 124),
            (("job", "run_attempt"), 1),
            (("job", "head_sha"), "0" * 40),
            (("job", "name"), "other"),
            (("job", "conclusion"), "failure"),
            (("execution", "workflow_blob"), "0" * 40),
            (("execution", "workflow_sha256"), "0" * 64),
            (("execution", "helper_sha256"), "0" * 64),
            (("execution", "workflow_ref"), "foreign-ref"),
            (("job_log", "job_id"), 457),
            (("job_log", "sha256"), "0" * 64),
            (("job_log", "bytes"), 1),
        ]
        for path, value in changes:
            context = copy.deepcopy(original)
            target = context
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = value
            with self.subTest(path=path):
                with self.assertRaises(R.Rejected):
                    R.external_context(context, log)

    def test_each_required_step_must_be_unique_successful_and_ordered(self):
        original, log = context_and_log()
        for index in range(len(R.REQUIRED_STEPS)):
            for mutation in ("skip", "remove", "duplicate"):
                context = copy.deepcopy(original)
                steps = context["job"]["steps"]
                if mutation == "skip":
                    steps[index]["conclusion"] = "skipped"
                elif mutation == "remove":
                    del steps[index]
                else:
                    steps.append(copy.deepcopy(steps[index]))
                with self.subTest(index=index, mutation=mutation):
                    with self.assertRaises(R.Rejected):
                        R.external_context(context, log)
        context = copy.deepcopy(original)
        context["job"]["steps"][0]["number"] = 999
        with self.assertRaises(R.Rejected):
            R.external_context(context, log)

    def test_changed_artifact_metadata_and_digest_do_not_inherit_acceptance(self):
        original, log = context_and_log()
        for key, value in [
            ("id", 2000), ("name", "lean-checkpoint-2"), ("expired", True),
            ("digest", "sha256:" + "0" * 64), ("size_in_bytes", 512 * 1024**2 + 1),
            ("workflow_run", {"id": 122, "head_sha": TEST_HEAD}),
        ]:
            context = copy.deepcopy(original)
            context["artifacts"]["evidence"][key] = value
            with self.subTest(key=key):
                with self.assertRaises(R.Rejected):
                    R.external_context(context, log)
        context = copy.deepcopy(original)
        context["artifacts"]["checkpoint"]["id"] = 1001
        with self.assertRaises(R.Rejected):
            R.external_context(context, log)


    def test_action_output_digest_must_be_bare_lowercase_sha256(self):
        for changed_digest in ("sha256:" + "c" * 64, "C" * 64, "c" * 63):
            parts = list(fixture_parts())
            parts[-1]["evidence_artifact_digest"] = changed_digest
            context, log = context_and_log(parts)
            with self.subTest(changed_digest=changed_digest):
                with self.assertRaisesRegex(R.Rejected, "upload digest"):
                    R.external_context(context, log)

    def test_postupload_final_record_missing_duplicate_or_failed_is_rejected(self):
        for mode in ("missing", "duplicate", "failed", "wrong-upload"):
            parts = list(fixture_parts())
            context, log = context_and_log(parts)
            if mode == "missing":
                log = log.replace(emitted(parts[-1]).encode(), b"")
            elif mode == "duplicate":
                log += emitted(parts[-1]).encode()
            else:
                changed = copy.deepcopy(parts[-1])
                if mode == "failed":
                    changed["reasons"] = ["fresh was not run"]
                    changed["status"] = "incomplete-or-failed"
                else:
                    changed["checkpoint_artifact_id"] = "9999"
                log = log.replace(emitted(parts[-1]).encode(), emitted(changed).encode())
            bind_log(context, log)
            with self.subTest(mode=mode):
                with self.assertRaises(R.Rejected):
                    R.external_context(context, log)

    def test_echoed_shell_json_is_not_an_emitted_final_receipt(self):
        parts = fixture_parts()
        context, log = context_and_log(parts)
        actual = emitted(parts[-1]).encode()
        shell = (STAMP + "##[group]Run python3 check.py\n" + emitted(parts[-1])
                 + STAMP + "##[endgroup]\n").encode()
        only_echo = log.replace(actual, shell)
        bind_log(context, only_echo)
        with self.assertRaisesRegex(R.Rejected, "exactly one emitted"):
            R.external_context(context, only_echo)
        log_with_echo = log + shell
        bind_log(context, log_with_echo)
        self.assertEqual(R.external_context(context, log_with_echo)["final"], parts[-1])


    def test_final_schema_outside_final_command_or_time_window_is_rejected(self):
        original, log = context_and_log()
        for mode in ("wrong-command", "wrong-step-time", "only-earlier-output"):
            context = copy.deepcopy(original)
            changed = log
            if mode == "wrong-command":
                changed = changed.replace(b'##[group]Run python3 "$HELPER_PATH" final',
                                          b"##[group]Run python3 arbitrary.py")
            elif mode == "wrong-step-time":
                context["job"]["steps"][-1]["started_at"] = "2026-12-08T08:10:10Z"
                context["job"]["steps"][-1]["completed_at"] = "2026-12-08T08:10:11Z"
            else:
                line = emitted(fixture_parts()[-1]).encode()
                changed = line.replace(FINAL_STAMP.encode(), STAMP.encode()) + changed.replace(line, b"")
            bind_log(context, changed)
            with self.subTest(mode=mode):
                with self.assertRaises(R.Rejected):
                    R.external_context(context, changed)

    def test_ansi_echo_and_untimestamped_text_are_not_output_records(self):
        final = fixture_parts()[-1]
        log = (json.dumps(final) + "\n" + STAMP + "\x1b[36;1m" + json.dumps(final) + "\x1b[0m\n").encode()
        with self.assertRaises(R.Rejected):
            R.one_record(R.emitted_lines(log), R.FINAL_SCHEMA)


class RecoveryReceiptTests(unittest.TestCase):
    def setUp(self):
        self.parts = fixture_parts()
        self.context, self.log = context_and_log(self.parts)
        self.verified = R.external_context(self.context, self.log)
        self.evidence = MemoryEvidence(self.parts)
        self.core = {"private_prefix": "/checkout/.lean-ci/runs/123/strict/",
                     "repo_prefix": "/checkout/"}

    def test_actual_fixed_control_bytes_and_synthetic_receipt_bindings(self):
        identity = R.recovery_identity(self.evidence, self.context, self.verified)
        result = R.phase_and_quiescence(self.evidence, identity, self.verified, self.core)
        self.assertTrue(result["quiescent"])
        self.assertEqual(result["borrowed_links"], 1)

    def test_changed_actual_control_or_event_cannot_be_rebound_from_archive(self):
        for key in ("control_commit", "event_commit"):
            context = copy.deepcopy(self.context)
            context["execution"][key] = "9" * 40
            verified = R.external_context(context, self.log)
            with self.subTest(key=key):
                with self.assertRaises(R.Rejected):
                    R.recovery_identity(self.evidence, context, verified)

    def test_legacy_control_or_postupload_final_inside_zip_is_rejected(self):
        for name in ("executed-workflow.yml", "executed-workflow-identity.json",
                     "checkpoint.json", "final.json", R.RECOVERY + "final.json"):
            evidence = MemoryEvidence(self.parts)
            evidence.members[name] = None
            with self.subTest(name=name):
                with self.assertRaises(R.Rejected):
                    R.recovery_identity(evidence, self.context, self.verified)

    def test_changed_workflow_or_supervisor_bytes_are_rejected(self):
        for name in ("supervisor.py", "executed-workflow.yml"):
            evidence = MemoryEvidence(self.parts)
            evidence.data[R.RECOVERY + name] += b"\n# changed\n"
            with self.subTest(name=name):
                with self.assertRaises(R.Rejected):
                    R.recovery_identity(evidence, self.context, self.verified)

    def test_phase_timeout_orphan_and_identity_changes_are_rejected(self):
        original = self.parts[1]
        for key, value in [
            ("status", "budget-exhausted"), ("exit_code", 124),
            ("quiescent", False), ("budget_exhausted", True),
            ("orphaned_after_zero_exit", True), ("run_attempt", "1"),
            ("source_commit", "0" * 40), ("tag", TEST_TAG_FRESH),
            ("budget_seconds", 225 * 60 + 1), ("acceptance", "accepted"),
        ]:
            changed = copy.deepcopy(original)
            changed[key] = value
            with self.subTest(key=key):
                with self.assertRaises(R.Rejected):
                    R.phase_receipt(changed, "incremental", self.parts[0])


    def test_process_scope_accepts_only_exact_safe_denial_classes(self):
        baseline = self.parts[1]["process_baseline"]
        before = {"pid": 77, "start_ticks": 7001, "state": "S", "uids": [1001] * 4}
        cases = [
            (None, "gone-or-no-longer-same-user"),
            (dict(before, start_ticks=7002), "identity-changed-during-read"),
            (dict(before, state="Z"), "non-writing-dead-task"),
            (dict(before), "exact-pre-tag-baseline-identity"),
        ]
        for after, reason in cases:
            observations = {"77:7001:" + reason: {"before": before, "after": after, "reason": reason}}
            with self.subTest(reason=reason):
                R.process_scope(baseline, observations, 101, 100)

    def test_new_live_unreadable_and_falsely_classified_processes_are_rejected(self):
        baseline = self.parts[1]["process_baseline"]
        before = {"pid": 88, "start_ticks": 8001, "state": "S", "uids": [1001] * 4}
        for reason in ("new-live-unreadable-refused", "exact-pre-tag-baseline-identity",
                       "gone-or-no-longer-same-user", "identity-changed-during-read",
                       "non-writing-dead-task"):
            observations = {"88:8001:" + reason: {"before": before, "after": dict(before), "reason": reason}}
            with self.subTest(reason=reason):
                with self.assertRaises(R.Rejected):
                    R.process_scope(baseline, observations, 101, 100)
        # A PID match alone is insufficient when its creation time changed.
        reused = dict(before, pid=77)
        observations = {"77:8001:exact-pre-tag-baseline-identity": {
            "before": reused, "after": dict(reused), "reason": "exact-pre-tag-baseline-identity"}}
        with self.assertRaises(R.Rejected):
            R.process_scope(baseline, observations, 101, 100)

    def test_baseline_cannot_be_late_foreign_uid_or_exempt_new_leader(self):
        for mode in ("late", "foreign-uid", "new-leader"):
            phase = copy.deepcopy(self.parts[1])
            baseline = phase["process_baseline"]
            if mode == "late":
                baseline["captured_monotonic"] = 102
            elif mode == "foreign-uid":
                baseline["uid"] = 9999
            else:
                baseline["identities"][str(phase["leader"]["pid"])] = phase["leader"]["start_ticks"]
            with self.subTest(mode=mode):
                with self.assertRaises(R.Rejected):
                    R.phase_receipt(phase, "incremental", self.parts[0])

    def test_quiescence_must_preserve_the_original_phase_baseline(self):
        evidence = MemoryEvidence(self.parts)
        q = evidence.json(R.RECOVERY + "quiescence.json")
        q["phases"]["fresh"]["process_baseline"]["identities"]["999"] = 9001
        evidence.set_json(R.RECOVERY + "quiescence.json", q)
        context, log = context_and_log(self.parts)
        log = log.replace(emitted(self.parts[4]).encode(), emitted(q).encode())
        bind_log(context, log)
        verified = R.external_context(context, log)
        with self.assertRaisesRegex(R.Rejected, "exact original process baseline"):
            R.phase_and_quiescence(evidence, self.parts[0], verified, self.core)

    def test_borrowed_entry_may_not_be_owned_stale_or_retargeted(self):
        for mode in ("owned", "duplicate", "retarget", "traversal"):
            evidence = MemoryEvidence(self.parts)
            borrowed = evidence.json(R.RECOVERY + "borrowed-links.json")
            entry = borrowed["entries"][0]
            if mode == "owned":
                entry["relative"] = R.ROOTS[0].replace(".", "/") + ".olean"
                entry["source"] = borrowed["built"] + "/" + entry["relative"]
            elif mode == "duplicate":
                borrowed["entries"].append(copy.deepcopy(entry))
                borrowed["entries_count"] = 2
            elif mode == "retarget":
                entry["source"] = "/foreign/Existing.olean"
            else:
                entry["relative"] = "../escape.olean"
            evidence.set_json(R.RECOVERY + "borrowed-links.json", borrowed)
            with self.subTest(mode=mode):
                with self.assertRaises(R.Rejected):
                    R.phase_and_quiescence(evidence, self.parts[0], self.verified, self.core)

    def test_quiescence_cannot_precede_or_omit_fresh_phase(self):
        for mode in ("early", "missing", "false", "other-tag"):
            evidence = MemoryEvidence(self.parts)
            q = evidence.json(R.RECOVERY + "quiescence.json")
            if mode == "early":
                q["observed_unix"] = 1001
            elif mode == "missing":
                del q["phases"]["fresh"]
            elif mode == "false":
                q["quiescent"] = False
            else:
                q["phases"]["fresh"]["tag"] = TEST_TAG_INC
            evidence.set_json(R.RECOVERY + "quiescence.json", q)
            # Even a consistently edited transcript must fail the semantic gate.
            context, log = context_and_log(self.parts)
            log = log.replace(emitted(self.parts[4]).encode(), emitted(q).encode())
            bind_log(context, log)
            verified = R.external_context(context, log)
            with self.subTest(mode=mode):
                with self.assertRaises(R.Rejected):
                    R.phase_and_quiescence(evidence, self.parts[0], verified, self.core)


class BootstrapAndFrozenGateTests(unittest.TestCase):
    def portable(self):
        p = R.BOOTSTRAP
        identity = {"synthetic": "ABI checked separately by unchanged proof core"}
        value = {"source_commit": R.SOURCE, "kind": "reviewed-portable-checkpoint",
                 "pins": copy.deepcopy(p), "identity": identity,
                 "producer": {"GITHUB_REPOSITORY": R.REPOSITORY,
                              "GITHUB_RUN_ID": str(p["run"]),
                              "GITHUB_RUN_ATTEMPT": str(p["attempt"]),
                              "GITHUB_SHA": p["source"]},
                 "acceptance": "dependency-progress-only",
                 "original_controller_checkpoint_pin": "unchanged fallback configuration; not used here"}
        external = {"kind": value["kind"],
                    "run": {"id": p["run"], "run_attempt": p["attempt"], "head_sha": p["head"],
                            "path": p["workflow"], "event": p["event"], "status": "completed",
                            "conclusion": "success", "head_repository": {"full_name": R.REPOSITORY}},
                    "job": {"id": p["job"], "run_id": p["run"], "run_attempt": p["attempt"],
                            "head_sha": p["head"], "name": "lean", "status": "completed",
                            "conclusion": "success"},
                    "artifact": {"id": p["artifact"], "name": p["artifact_name"],
                                 "expired": False, "size_in_bytes": p["artifact_bytes"],
                                 "digest": "sha256:" + p["artifact_sha256"],
                                 "workflow_run": {"id": p["run"], "head_sha": p["head"]}}}
        return value, external, identity

    def test_owned_cache_only_and_exact_actual_restore_log(self):
        value = {"source_commit": R.SOURCE, "kind": "actions-cache",
                 "matched_key": TEST_KEY, "acceptance": "dependency-progress-only",
                 "producer_not_inferred": True}
        external = {"kind": "actions-cache", "matched_key": TEST_KEY}
        self.assertTrue(R.bootstrap_review(value, external, {}, ["Cache restored from key: " + TEST_KEY])["producer_not_inferred"])
        with self.assertRaises(R.Rejected):
            R.bootstrap_review(value, external, {}, [])
        bad = copy.deepcopy(value)
        bad["matched_key"] = "lean-v1-" + R.ABI + "-foreign-123-1"
        with self.assertRaises(R.Rejected):
            R.bootstrap_review(bad, dict(external, matched_key=bad["matched_key"]), {},
                               ["Cache restored from key: " + bad["matched_key"]])

    def test_exact_portable_pin_and_independent_api_context(self):
        value, external, identity = self.portable()
        result = R.bootstrap_review(value, external, identity, [])
        self.assertFalse(result["large_checkpoint_downloaded_by_this_checker"])
        for field, replacement in (("head", "0" * 40), ("artifact_sha256", "0" * 64),
                                   ("source", "0" * 40), ("checkpoint_sha256", "0" * 64)):
            changed = copy.deepcopy(value)
            changed["pins"][field] = replacement
            with self.subTest(field=field):
                with self.assertRaises(R.Rejected):
                    R.bootstrap_review(changed, external, identity, [])
        wrong = copy.deepcopy(external)
        wrong["job"]["conclusion"] = "cancelled"
        with self.assertRaises(R.Rejected):
            R.bootstrap_review(value, wrong, identity, [])

    def test_fallback_configuration_is_not_actual_bootstrap(self):
        value, external, identity = self.portable()
        value["pins"] = copy.deepcopy(R.B.CHECKPOINT_PIN)
        with self.assertRaises(R.Rejected):
            R.bootstrap_review(value, external, identity, [])

    def test_source_projection_is_mandatory_and_cannot_be_changed(self):
        with self.assertRaises(R.Rejected):
            R.required_source_map(None)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "changed-map.json"
            path.write_text(json.dumps({"JainFirst/Synthetic.lean": "0" * 64}))
            with self.assertRaises(R.Rejected):
                R.required_source_map(path)


    def test_changed_frozen_checker_bytes_fail_before_cli_or_archive_access(self):
        here = Path(__file__).resolve().parent
        for changed_name in R.FROZEN:
            with self.subTest(changed_name=changed_name), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                candidate = root / "review_trine_breaking_recovery_evidence.py"
                candidate.write_bytes(Path(R.__file__).read_bytes())
                for name in R.FROZEN:
                    data = (here / name).read_bytes()
                    if name == changed_name:
                        data += b"\n# changed frozen proof gate\n"
                    (root / name).write_bytes(data)
                result = subprocess.run([sys.executable, str(candidate), "--help"],
                                        capture_output=True, text=True, timeout=10)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Frozen checker differs: " + changed_name, result.stderr)

    def test_frozen_source_and_compiler_gate_blocks_are_exactly_preserved(self):
        here = Path(__file__).resolve().parent
        old = (here / "review_trine_breaking_evidence.py").read_text()
        new = Path(R.__file__).read_text()
        start = '    roots = {p["package"]'
        end = '    producer = e.json("producer.json")'
        plan = old[old.index(start):old.index(end, old.index(start))]
        core_start = '    fresh = e.json("fresh-summary.json")'
        core_end = '    audit = audit_review(e.read("logs/" + audits[0] + ".log"), p)\n'
        i = old.index(core_start)
        core = old[i:old.index(core_end, i) + len(core_end)]
        self.assertEqual(hashlib.sha256(plan.encode()).hexdigest(),
                         "729dce0df71c46fede226f73ab0757847627395cf0a715aa3217fd34e3d9d8e4")
        self.assertEqual(hashlib.sha256(core.encode()).hexdigest(),
                         "71b23916d51a7667b008bdf0d92466a60bc069ff364a103d3702c2245cad2680")
        self.assertIn(plan, new)
        self.assertIn(core, new)
        self.assertEqual(len(R.P["public"]), 16)
        self.assertEqual(len(R.ROOTS) * len(R.PARTS), 30)


if __name__ == "__main__":
    unittest.main()
