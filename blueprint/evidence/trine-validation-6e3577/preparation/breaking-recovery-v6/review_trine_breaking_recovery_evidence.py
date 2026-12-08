#!/usr/bin/env python3
"""Additive offline review of the fixed V6 breaking-recovery evidence.

The context and complete job log must be authenticated independently from GitHub,
not reconstructed from the evidence ZIP. This checks compiler evidence; it never
promotes a blueprint node or creates mathematical/original-contract acceptance.
The original breaking and common checkers are immutable sibling dependencies.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import math
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile

FROZEN = {
    "review_trine_breaking_evidence.py": "fb06a13997183c6103a4d1e7c0a41b8000f08d2c5f8affd4bc15ca3cd62e745c",
    "review_trine_evidence.py": "bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44",
}


def load_frozen():
    root = Path(__file__).resolve().parent
    for name, expected in FROZEN.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError("Frozen checker differs: " + name)
    spec = importlib.util.spec_from_file_location(
        "trine_frozen_breaking_for_recovery", root / "review_trine_breaking_evidence.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


B = load_frozen()
Rejected, need, sha, js = B.Rejected, B.need, B.sha, B.js
Evidence, PARTS, COMMON, ALLOWED, ABI = B.Evidence, B.PARTS, B.COMMON, B.ALLOWED, B.ABI
INHERITED_SOURCES = B.INHERITED_SOURCES
audit_review, normalized_imports, owned_dependency = (
    B.audit_review, B.normalized_imports, B.owned_dependency)
PROFILE = "index-two-breaking-recovery-v6"
P = B.PROFILES["index-two-breaking"]
SOURCE, BASE, REPOSITORY = P["commit"], P["base"], B.REPOSITORY
WORKFLOW = ".github/workflows/trine-breaking-recovery-6e3577.yml"
HELPER = "ci/lean/trine_breaking_recovery_6e3577.py"
BRANCH = "codex/trine-breaking-recovery-20261208-6e3577"
WORKFLOW_BLOB = "42f5e4875dd83f2a4477dba1d548ce2fd207d4ad"
WORKFLOW_SHA256 = "026c12d6f1c577be90bebddea066110a8e60f2c80a50555dacc80d5844898787"
HELPER_BLOB = "a6bb3120ae86aa7b26287742c4cdb8e1bd6ae2a0"
HELPER_SHA256 = "f215c3551cad31b3174f40c0250fc583eef3d67cc38df2a9839b8ea710e41a67"
UPSTREAM_SHA256 = "512886c560ac28e602f11fefe9a999db23e278fc7abb1065dd23df2416b176f0"
UPSTREAM_GIT_BLOB = "6c39ccd1895039f211942cc36be870e7f5cdceac"
CITATION_MAP_SHA256 = "a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343"
RECOVERY = "recovery-6e3577/"
RECOVERY_MEMBERS = {
    "identity.json", "executed-workflow.yml", "supervisor.py", "self-tests.json",
    "bootstrap.json", "incremental.json", "fresh.json", "borrowed-links.json",
    "quiescence.json",
}
SOURCE_PINS = {k: COMMON[k] for k in (
    "tools/lean/ci.py", "tools/lean/lean_gate.py",
    "ci/lean/validate_trine_breaking_6e3577.py",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json")}
SOURCE_PINS[P["manifest"]] = P["manifest_sha256"]
ROOTS = [P["package"] + "." + leaf for leaf in P["sources"]]
OWNED_CACHE_PREFIX = "lean-v1-" + ABI + "-trine-breaking-recovery-6e3577-" + SOURCE + "-"
IDENTITY_SCHEMA = "trine-breaking-recovery-identity/v1"
FINAL_SCHEMA = "trine-breaking-recovery-result/v1"
QUIESCENCE_SCHEMA = "trine-quiescence/v2"
SELF_TEST_SCHEMA = "trine-recovery-self-tests/v2"
FINAL_STEP = "Keep incomplete validation unsuccessful after preserving progress"
REQUIRED_STEPS = (
    "Load only the reviewed owned supervisor",
    "Record actual workflow and immutable original source",
    "Test supervisor process safety without credentials",
    "Test unchanged common tooling and original private namespace",
    "Reserve the original required space on this disposable hosted runner",
    "Install the pinned original compiler",
    "Compute and check the original compatible ABI",
    "Restore compatible incremental progress",
    "Authenticate explicit reviewed bootstrap when no cache matched",
    "Restore locked packages and official mathlib cache",
    "Plan exactly the unchanged original breaking contribution",
    "Bounded original incremental dependency build",
    "Original five fresh roots exhaustive audit and expanded Check",
    "Stop only owned tagged processes and prove quiescence",
    "Save only quiescent compatible progress",
    "Export unchanged original evidence with owned recovery receipts",
    "Pack a portable checkpoint even for a bounded incomplete build",
    "Upload original proof and recovery evidence",
    "Upload the verified portable progress checkpoint",
    FINAL_STEP,
)
SELF_TEST_CHECKS = [
    "exact pre-tag unreadable identity is excluded",
    "new live unreadable and baseline PID reuse both fail closed",
    "gone reused zombie and dead denied-read rechecks classified",
    "PID/start-time mismatch refuses signal",
    "normal child completes with zero-tagged-process receipt",
    "soft-stop handler runs before checkpoint admission",
    "detached tagged grandchild killed; untagged sentinel untouched",
    "failed cleanup forbids cache and portable checkpoint",
]

BOOTSTRAP = {
    "run": 48001912261,
    "attempt": 1,
    "job": 147272579150,
    "workflow": ".github/workflows/lean-ci.yml",
    "event": "pull_request",
    "head": "866934f2d22117f2f5c0f52965ba0965cc8ab443",
    "source": "f6b17063ff645c9112cb111a302ff540bdd42430",
    "artifact": 16142574952,
    "artifact_name": "lean-checkpoint-1",
    "artifact_bytes": 2773478243,
    "artifact_sha256": "eebbb9c840cd7a2173a44ba734e18195e1ccc21a9ba859e4404ce39e0d2bfa0e",
    "checkpoint_bytes": 2773477885,
    "checkpoint_sha256": "c4f16cca01adaf4632107077f772b47813eaf0a7c570402cedd3334c371b3fa4",
    "checkpoint_files": 83011,
}

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fixed_keys(value, keys, label):
    need(isinstance(value, dict) and value.keys() == set(keys.split()), label + " schema differs")


def positive_int(value, label):
    need(type(value) is int and value > 0, label + " must be a positive integer")
    return value


def finite_number(value, label):
    need(type(value) in (int, float) and math.isfinite(value) and value >= 0,
         label + " must be finite and nonnegative")
    return value


def commit(value, label):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value), label + " is not a Git commit")
    return value


def digest(value, label):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value), label + " is not a SHA256")
    return value


def emitted_lines(log):
    """Only timestamped output; omit echoed shell commands, ANSI and runner directives."""
    result = []
    echo_depth = 0
    for line in log.decode("utf-8", errors="strict").splitlines():
        match = re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z (.*)", line)
        if not match:
            continue
        payload = match.group(1)
        if payload.startswith("##[group]Run "):
            echo_depth += 1
            continue
        if echo_depth:
            if payload.startswith("##[group]"):
                echo_depth += 1
            elif payload.startswith("##[endgroup]"):
                echo_depth -= 1
            continue
        if "\x1b" not in payload and not payload.startswith("##["):
            result.append(payload)
    need(echo_depth == 0, "Unterminated echoed-command group in authenticated log")
    return result



def utc_seconds(value):
    need(isinstance(value, str) and value.endswith("Z"), "Missing authenticated UTC step boundary")
    return datetime.fromisoformat(value[:-1] + "+00:00").timestamp()


def final_step_lines(log, job):
    """Bind output to the final command group AND authenticated API step times."""
    step = [s for s in job["steps"] if s["name"] == FINAL_STEP]
    need(len(step) == 1, "Exact final step is not unique")
    lower = utc_seconds(step[0]["started_at"])
    # GitHub API step times have whole-second precision; include that last second.
    upper = utc_seconds(step[0]["completed_at"]) + 1
    need(lower < upper, "Invalid final-step time window")
    rows = []
    for line in log.decode("utf-8", errors="strict").splitlines():
        m = re.fullmatch(r"(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z) (.*)", line)
        if m:
            rows.append((utc_seconds(m.group(1)), m.group(2)))
    marker = '##[group]Run python3 "$HELPER_PATH" final'
    starts = [i for i, (_, payload) in enumerate(rows) if payload == marker]
    need(len(starts) == 1, "Exact final command group is missing or duplicated")
    start = starts[0]
    need(lower <= rows[start][0] < upper, "Final command is outside authenticated final-step time")
    depth = 1
    end = start + 1
    while end < len(rows) and depth:
        payload = rows[end][1]
        if payload.startswith("##[group]"):
            depth += 1
        elif payload.startswith("##[endgroup]"):
            depth -= 1
        end += 1
    need(depth == 0, "Final command echo is not closed")
    result = []
    for when, payload in rows[end:]:
        if payload.startswith("##[group]"):
            break
        if not lower <= when < upper:
            continue
        if "\x1b" not in payload and not payload.startswith("##["):
            result.append(payload)
    return result


def one_record(lines, schema):
    candidates = []
    for line in lines:
        if not line.startswith("{"):
            continue
        try:
            value = js(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and value.get("schema") == schema:
            candidates.append(value)
    need(len(candidates) == 1, "Expected exactly one emitted " + schema)
    return candidates[0]


def artifact_identity(value, run, expected_name, label):
    positive_int(value["id"], label + ".id")
    need(value["name"] == expected_name and value["expired"] is False,
         label + " name/availability differs")
    positive_int(value["size_in_bytes"], label + ".size")
    need(value["workflow_run"]["id"] == run["id"]
         and value["workflow_run"]["head_sha"] == run["head_sha"],
         label + " is not bound to the authenticated run/head")
    need(isinstance(value["digest"], str) and value["digest"].startswith("sha256:"),
         label + " lacks an API digest")
    digest(value["digest"][7:], label + ".digest")


def external_context(context, log):
    """Validate independently supplied API/log facts before trusting any ZIP field."""
    need(context["schema"] == "trine-breaking-recovery-external-context/v1",
         "Wrong recovery external-context schema")
    need(context["repository"] == REPOSITORY and context["source_commit"] == SOURCE,
         "External repository/proof pin differs")
    need(context["authentication"]["source"] == "independent-github-api-and-completed-job-log"
         and context["authentication"]["archive_fields_used_as_authority"] is False,
         "External facts must be authenticated independently of the archive")
    run, job, execution = context["run"], context["job"], context["execution"]
    positive_int(run["id"], "run.id")
    positive_int(run["run_attempt"], "run.attempt")
    positive_int(job["id"], "job.id")
    need(run["status"] == "completed" and run["conclusion"] == "success"
         and job["status"] == "completed" and job["conclusion"] == "success",
         "Both actual run and exact proof job must have completed successfully")
    need(run["repository"]["full_name"] == REPOSITORY
         and run["head_repository"]["full_name"] == REPOSITORY
         and run["event"] == "pull_request" and run["path"] == WORKFLOW
         and run["head_branch"] == BRANCH, "Wrong recovery run repository/branch/workflow/event")
    commit(run["head_sha"], "run.head")
    need(job["run_id"] == run["id"] and job["run_attempt"] == run["run_attempt"]
         and job["head_sha"] == run["head_sha"] and job["name"] == "recover",
         "Exact job is not bound to the authenticated recovery run")
    numbers = []
    for name in REQUIRED_STEPS:
        found = [s for s in job["steps"] if s["name"] == name]
        need(len(found) == 1 and found[0]["status"] == "completed"
             and found[0]["conclusion"] == "success", "Required actual step did not pass: " + name)
        numbers.append(positive_int(found[0]["number"], "step.number"))
    need(numbers == sorted(set(numbers)), "Required actual workflow steps are not uniquely ordered")
    commit(execution["control_commit"], "execution.control_commit")
    commit(execution["event_commit"], "execution.event_commit")
    positive_int(execution["pull_request"], "execution.pull_request")
    expected_ref = REPOSITORY + "/" + WORKFLOW + "@refs/pull/" + str(execution["pull_request"]) + "/merge"
    need(execution["workflow_ref"] == expected_ref, "Actual workflow ref differs")
    need(execution["workflow_blob"] == WORKFLOW_BLOB
         and execution["workflow_sha256"] == WORKFLOW_SHA256
         and execution["helper_blob"] == HELPER_BLOB
         and execution["helper_sha256"] == HELPER_SHA256,
         "Externally authenticated V6 controls differ")
    need(context["job_log"]["job_id"] == job["id"]
         and context["job_log"]["run_id"] == run["id"]
         and context["job_log"]["run_attempt"] == run["run_attempt"]
         and context["job_log"]["bytes"] == len(log)
         and context["job_log"]["sha256"] == sha(log), "Complete independent job-log identity differs")
    need(0 < len(log) <= 128 * 1024**2, "Job log exceeds bounded review input")
    evidence, checkpoint = context["artifacts"]["evidence"], context["artifacts"]["checkpoint"]
    artifact_identity(evidence, run, "trine-breaking-recovery-evidence-" + SOURCE + "-" + str(run["run_attempt"]), "evidence artifact")
    artifact_identity(checkpoint, run, "lean-checkpoint-" + str(run["run_attempt"]), "portable checkpoint artifact")
    need(evidence["id"] != checkpoint["id"] and evidence["size_in_bytes"] <= 512 * 1024**2,
         "Evidence artifact must be separate from the large portable checkpoint")
    lines = emitted_lines(log)
    final = one_record(final_step_lines(log, job), FINAL_SCHEMA)
    need(final == one_record(lines, FINAL_SCHEMA), "Final receipt is ambiguous outside its actual step")
    fixed_keys(final, "schema source_commit status reasons checkpoint_artifact_id checkpoint_artifact_digest evidence_artifact_id evidence_artifact_digest acceptance requirement", "Final emitted receipt")
    need(final["source_commit"] == SOURCE
         and final["status"] == "fresh-compiler-pass-independent-review-required"
         and final["reasons"] == [] and final["acceptance"] == "none",
         "Actual post-upload final gate did not succeed")
    for label, artifact in (("evidence", evidence), ("checkpoint", checkpoint)):
        emitted_digest = digest(final[label + "_artifact_digest"], "Final " + label + " upload digest")
        need(final[label + "_artifact_id"] == str(artifact["id"])
             and emitted_digest == artifact["digest"].removeprefix("sha256:"),
             "Final emitted upload identity differs: " + label)
    need(final["requirement"] == "Independent actual-origin audit and original-contract review still required; no blueprint status change.",
         "Final receipt acceptance boundary differs")
    return {"run_id": run["id"], "run_attempt": run["run_attempt"],
            "event_commit": execution["event_commit"], "control_commit": execution["control_commit"],
            "workflow_ref": execution["workflow_ref"], "run_conclusion": run["conclusion"],
            "job_conclusion": job["conclusion"], "lines": lines, "final": final}


def recovery_identity(e, context, verified):
    need({n[len(RECOVERY):] for n in e.members if n.startswith(RECOVERY)} == RECOVERY_MEMBERS,
         "Recovery receipt inventory differs; post-upload final.json is not an evidence member")
    need(not {"executed-workflow.yml", "executed-workflow-identity.json", "checkpoint.json", "final.json"} & e.members.keys(),
         "Legacy control/checkpoint or post-upload final files cannot substitute for recovery provenance")
    workflow, helper = e.read(RECOVERY + "executed-workflow.yml"), e.read(RECOVERY + "supervisor.py")
    need(len(workflow) == 8703 and sha(workflow) == WORKFLOW_SHA256 and git_blob(workflow) == WORKFLOW_BLOB,
         "Actual recovery workflow bytes differ from reviewed V6")
    need(len(helper) == 44693 and sha(helper) == HELPER_SHA256 and git_blob(helper) == HELPER_BLOB,
         "Actual recovery supervisor bytes differ from reviewed V6")
    identity = e.json(RECOVERY + "identity.json")
    fixed_keys(identity, "schema repository run_id run_attempt source_commit comparison_base source_pins helper_sha256 control_commit control_path control_blob control_sha256 event_commit workflow_ref boot_id started_unix started_monotonic compile_deadline_monotonic compile_budget_seconds acceptance", "Recovery identity")
    need(identity == one_record(verified["lines"], IDENTITY_SCHEMA), "ZIP identity differs from actual emitted identity")
    need(identity["schema"] == IDENTITY_SCHEMA and identity["repository"] == REPOSITORY
         and identity["source_commit"] == SOURCE and identity["comparison_base"] == BASE
         and identity["source_pins"] == SOURCE_PINS, "Recovery source/base/pin identity differs")
    for key in ("control_commit", "event_commit", "workflow_ref"):
        need(identity[key] == verified[key], "Recovery actual execution differs: " + key)
    need(identity["run_id"] == str(verified["run_id"])
         and identity["run_attempt"] == str(verified["run_attempt"])
         and identity["control_path"] == WORKFLOW and identity["control_blob"] == WORKFLOW_BLOB
         and identity["control_sha256"] == WORKFLOW_SHA256 and identity["helper_sha256"] == HELPER_SHA256,
         "Recovery same-job/control identity differs")
    need(identity["acceptance"] == "identity-only-no-proof-acceptance"
         and re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", identity["boot_id"]),
         "Recovery boot/acceptance identity differs")
    start = finite_number(identity["started_monotonic"], "identity.start")
    finite_number(identity["started_unix"], "identity.wall_start")
    need(identity["compile_budget_seconds"] == 255 * 60
         and identity["compile_deadline_monotonic"] == start + 255 * 60,
         "Reviewed cumulative compiler budget changed")
    tests = e.json(RECOVERY + "self-tests.json")
    fixed_keys(tests, "schema checks status scope", "Supervisor self-tests")
    need(tests == one_record(verified["lines"], SELF_TEST_SCHEMA)
         and tests["schema"] == SELF_TEST_SCHEMA and tests["status"] == "passed"
         and tests["checks"] == SELF_TEST_CHECKS
         and tests["scope"] == "process supervisor only; no Lean proof acceptance",
         "Actual supervisor self-tests are missing or changed")
    producer = e.json("producer.json")
    need(producer["source_commit"] == SOURCE and producer["checkpoint_pin"] == B.CHECKPOINT_PIN,
         "Original source/fallback checkpoint configuration changed")
    need(producer["producer"] == {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(verified["run_id"]),
        "GITHUB_RUN_ATTEMPT": str(verified["run_attempt"]),
        "GITHUB_SHA": verified["event_commit"], "GITHUB_WORKFLOW_REF": verified["workflow_ref"]},
        "Original producer differs from authenticated recovery execution")
    need(producer["acceptance"] == "compiler-evidence-only-independent-contract-and-audit-review-required",
         "Original producer acceptance boundary changed")
    return identity



def process_detail(value, uid):
    fixed_keys(value, "pid start_ticks state uids", "Process identity")
    positive_int(value["pid"], "process.pid")
    need(type(value["start_ticks"]) is int and value["start_ticks"] >= 0
         and isinstance(value["state"], str) and len(value["state"]) == 1,
         "Invalid process start/state")
    need(isinstance(value["uids"], list) and len(value["uids"]) == 4
         and all(type(x) is int and x >= 0 for x in value["uids"]) and uid in value["uids"],
         "Process does not carry the same-user UID metadata")


def process_scope(baseline, observations, phase_start, identity_start):
    fixed_keys(baseline, "schema uid captured_monotonic identities", "Pre-tag baseline")
    need(baseline["schema"] == "trine-process-baseline/v1"
         and type(baseline["uid"]) is int and baseline["uid"] >= 0
         and isinstance(baseline["identities"], dict), "Invalid pre-tag baseline")
    captured = finite_number(baseline["captured_monotonic"], "baseline.capture")
    need(identity_start <= captured <= phase_start, "Baseline was not captured before this phase tag")
    for pid, ticks in baseline["identities"].items():
        need(isinstance(pid, str) and re.fullmatch(r"[1-9][0-9]*", pid)
             and type(ticks) is int and ticks >= 0, "Invalid baseline PID/start identity")
    need(isinstance(observations, dict), "Invalid process scan observations")
    for key, value in observations.items():
        fixed_keys(value, "before after reason", "Denied-read diagnostic")
        before, after = value["before"], value["after"]
        process_detail(before, baseline["uid"])
        if after is not None:
            process_detail(after, baseline["uid"])
        if after is None:
            reason = "gone-or-no-longer-same-user"
        elif (before["pid"], before["start_ticks"]) != (after["pid"], after["start_ticks"]):
            reason = "identity-changed-during-read"
        elif after["state"] in ("Z", "X", "x"):
            reason = "non-writing-dead-task"
        elif baseline["identities"].get(str(after["pid"])) == after["start_ticks"]:
            reason = "exact-pre-tag-baseline-identity"
        else:
            raise Rejected("New live unreadable process cannot produce accepted evidence")
        need(value["reason"] == reason
             and key == f"{before['pid']}:{before['start_ticks']}:{reason}",
             "Denied-read classification or identity key differs")


def signal_inventory(values, uid):
    need(isinstance(values, list), "Invalid cleanup signal inventory")
    for item in values:
        fixed_keys(item, "signal pid start_ticks state uids", "Cleanup signal")
        need(item["signal"] in ("SIGTERM", "SIGKILL"), "Unreviewed cleanup signal")
        process_detail({k: v for k, v in item.items() if k != "signal"}, uid)


def phase_receipt(value, name, identity):
    fixed_keys(value, "schema source_commit run_id run_attempt phase tag argv budget_seconds started_unix started_monotonic status acceptance quiescent leader cleanup_signals exit_code budget_exhausted orphaned_after_zero_exit finished_unix process_baseline process_scan_observations", name + " phase")
    expected_tag = r"6e3577:" + identity["run_id"] + ":" + identity["run_attempt"] + ":" + name + r":[0-9a-f]{32}"
    need(value["schema"] == "trine-bounded-process/v2" and value["source_commit"] == SOURCE
         and value["run_id"] == identity["run_id"] and value["run_attempt"] == identity["run_attempt"]
         and value["phase"] == name and re.fullmatch(expected_tag, value["tag"]),
         "Phase same-job/source/tag differs: " + name)
    need(value["status"] == "completed" and type(value["exit_code"]) is int and value["exit_code"] == 0
         and value["quiescent"] is True and value["budget_exhausted"] is False
         and value["orphaned_after_zero_exit"] is False and value["acceptance"] == "none",
         "Phase failed, timed out, left writers, or claimed acceptance: " + name)
    start = finite_number(value["started_monotonic"], name + ".start")
    wall = finite_number(value["started_unix"], name + ".wall_start")
    end = finite_number(value["finished_unix"], name + ".wall_end")
    budget = finite_number(value["budget_seconds"], name + ".budget")
    need(start >= identity["started_monotonic"] and wall >= identity["started_unix"]
         and end >= wall and 0 < budget <= (225 * 60 if name == "incremental" else 255 * 60)
         and start + budget <= identity["compile_deadline_monotonic"] + 1,
         "Phase timing/budget differs: " + name)
    baseline = value["process_baseline"]
    process_scope(baseline, value["process_scan_observations"], start, identity["started_monotonic"])
    process_detail(value["leader"], baseline["uid"])
    need(baseline["identities"].get(str(value["leader"]["pid"])) != value["leader"]["start_ticks"],
         "New phase leader was incorrectly treated as pre-tag baseline")
    signal_inventory(value["cleanup_signals"], baseline["uid"])


def phase_and_quiescence(e, identity, verified, core):
    phases = {name: e.json(RECOVERY + name + ".json") for name in ("incremental", "fresh")}
    for name, value in phases.items():
        phase_receipt(value, name, identity)
    inc, fresh = phases["incremental"], phases["fresh"]
    argv = inc["argv"]
    need(isinstance(argv, list) and len(argv) == 4 and argv[2:] == ["child", "incremental"]
         and all(isinstance(x, str) for x in argv)
         and PurePosixPath(argv[0]).is_absolute()
         and PurePosixPath(argv[0]).name.startswith("python")
         and PurePosixPath(argv[1]).is_absolute()
         and PurePosixPath(argv[1]).name == "trine-breaking-recovery-6e3577.py",
         "Incremental phase command changed")
    need(fresh["argv"] == ["lake", "env", argv[0], argv[1], "child", "fresh"],
         "Fresh phase command changed")
    need(fresh["started_unix"] >= inc["finished_unix"]
         and fresh["started_monotonic"] >= inc["started_monotonic"],
         "Fresh phase started before completed dependency phase")
    q = e.json(RECOVERY + "quiescence.json")
    fixed_keys(q, "schema source_commit quiescent acceptance phases borrowed_links observed_unix", "Quiescence")
    need(q == one_record(verified["lines"], QUIESCENCE_SCHEMA)
         and q["schema"] == QUIESCENCE_SCHEMA and q["source_commit"] == SOURCE
         and q["quiescent"] is True and q["acceptance"] == "none"
         and q["phases"].keys() == phases.keys(), "Final quiescence is absent or mismatched")
    need(finite_number(q["observed_unix"], "quiescence.time") >= fresh["finished_unix"],
         "Quiescence predates fresh completion")
    for name, phase in phases.items():
        item = q["phases"][name]
        fixed_keys(item, "tag signals process_baseline process_scan_observations", "Quiescence phase")
        need(item["tag"] == phase["tag"] and item["process_baseline"] == phase["process_baseline"],
             "Quiescence phase tag or exact original process baseline differs")
        process_scope(item["process_baseline"], item["process_scan_observations"],
                      phase["started_monotonic"], identity["started_monotonic"])
        signal_inventory(item["signals"], item["process_baseline"]["uid"])
    need(inc["process_baseline"]["uid"] == fresh["process_baseline"]["uid"],
         "Compiler phases disagree on the runner UID")
    borrowed = e.json(RECOVERY + "borrowed-links.json")
    fixed_keys(borrowed, "schema source_commit helper_sha256 tag fresh built entries entries_count origin", "Borrowed-link inventory")
    need(borrowed["schema"] == "trine-original-borrowed-links/v1"
         and borrowed["source_commit"] == SOURCE and borrowed["helper_sha256"] == HELPER_SHA256
         and borrowed["tag"] == fresh["tag"]
         and borrowed["fresh"] == core["private_prefix"].rstrip("/")
         and borrowed["built"] == core["repo_prefix"] + ".lake/build/lib/lean"
         and borrowed["origin"] == "exact paths returned by unchanged original seed_namespace",
         "Borrowed-link source/helper/tag/workspace differs")
    need(type(borrowed["entries_count"]) is int and borrowed["entries_count"] > 0
         and borrowed["entries_count"] == len(borrowed["entries"]), "Borrowed-link census differs")
    seen = set()
    owned = [m.replace(".", "/") for m in ROOTS]
    for item in borrowed["entries"]:
        fixed_keys(item, "relative source device inode", "Borrowed-link entry")
        rel = B.safe_name(item["relative"])
        need(rel not in seen and (rel.startswith("JainFirst/") or rel.startswith("JainFirst."))
             and not any(rel.startswith(stem + ".") for stem in owned),
             "Duplicate, foreign or owned borrowed-link entry")
        seen.add(rel)
        need(item["source"] == borrowed["built"] + "/" + rel, "Borrowed-link original path changed")
        need(type(item["device"]) is int and item["device"] >= 0, "Invalid borrowed-link device")
        positive_int(item["inode"], "borrowed-link inode")
    fixed_keys(q["borrowed_links"], "removed inventory_sha256", "Borrowed-link cleanup")
    need(type(q["borrowed_links"]["removed"]) is int
         and 0 <= q["borrowed_links"]["removed"] <= borrowed["entries_count"]
         and q["borrowed_links"]["inventory_sha256"] == sha(e.read(RECOVERY + "borrowed-links.json")),
         "Quiescence does not bind exact borrowed-link inventory")
    return {"phases": {n: {"tag": v["tag"], "status": v["status"], "quiescent": True}
                       for n, v in phases.items()},
            "quiescent": True, "borrowed_links": borrowed["entries_count"]}


def bootstrap_review(value, external, compiler_identity, lines):
    need(value["source_commit"] == SOURCE and value["acceptance"] == "dependency-progress-only",
         "Bootstrap is not dependency-progress provenance")
    need(external["kind"] == value["kind"], "Independent bootstrap transport differs")
    if value["kind"] == "actions-cache":
        fixed_keys(value, "source_commit kind matched_key acceptance producer_not_inferred", "Cache bootstrap")
        key = value["matched_key"]
        need(value["producer_not_inferred"] is True and key == external["matched_key"]
             and re.fullmatch(re.escape(OWNED_CACHE_PREFIX) + r"[0-9]+-[0-9]+", key),
             "Cache bootstrap is outside the owned recovery namespace")
        restored = [line.removeprefix("Cache restored from key: ") for line in lines
                    if line.startswith("Cache restored from key: ")]
        need(restored == [key], "Actual log does not uniquely authenticate restored recovery cache key")
        return {"kind": value["kind"], "matched_key": key, "producer_not_inferred": True}
    need(value["kind"] == "reviewed-portable-checkpoint", "Unknown bootstrap transport")
    fixed_keys(value, "source_commit kind pins identity producer acceptance original_controller_checkpoint_pin", "Portable bootstrap")
    need(value["pins"] == BOOTSTRAP and value["identity"] == compiler_identity
         and value["original_controller_checkpoint_pin"] == "unchanged fallback configuration; not used here",
         "Actual bootstrap pin/ABI differs from the reviewed portable checkpoint")
    run, job, artifact = external["run"], external["job"], external["artifact"]
    need(run["id"] == BOOTSTRAP["run"] and run["run_attempt"] == BOOTSTRAP["attempt"]
         and run["head_sha"] == BOOTSTRAP["head"] and run["path"] == BOOTSTRAP["workflow"]
         and run["event"] == BOOTSTRAP["event"] and run["status"] == "completed"
         and run["conclusion"] == "success" and run["head_repository"]["full_name"] == REPOSITORY,
         "Independent bootstrap producer run differs")
    need(job["id"] == BOOTSTRAP["job"] and job["run_id"] == BOOTSTRAP["run"]
         and job["run_attempt"] == BOOTSTRAP["attempt"] and job["head_sha"] == BOOTSTRAP["head"]
         and job["name"] == "lean" and job["status"] == "completed" and job["conclusion"] == "success",
         "Independent bootstrap producer job differs")
    artifact_identity(artifact, run, BOOTSTRAP["artifact_name"], "bootstrap artifact")
    need(artifact["id"] == BOOTSTRAP["artifact"]
         and artifact["size_in_bytes"] == BOOTSTRAP["artifact_bytes"]
         and artifact["digest"] == "sha256:" + BOOTSTRAP["artifact_sha256"],
         "Independent bootstrap artifact differs")
    producer = value["producer"]
    need(producer["GITHUB_REPOSITORY"] == REPOSITORY
         and producer["GITHUB_RUN_ID"] == str(BOOTSTRAP["run"])
         and producer["GITHUB_RUN_ATTEMPT"] == str(BOOTSTRAP["attempt"])
         and producer["GITHUB_SHA"] == BOOTSTRAP["source"],
         "Actual bootstrap original producer identity differs")
    need(not any(line.startswith("Cache restored from key: ") for line in lines),
         "Portable bootstrap conflicts with a restored-cache log")
    return {"kind": value["kind"], "pins": BOOTSTRAP,
            "large_checkpoint_content_checked_by_pinned_producer": True,
            "large_checkpoint_downloaded_by_this_checker": False}


def required_source_map(path):
    need(path is not None, "The independently reviewed compiler-source map is mandatory")
    need(path.stat().st_size == 293280, "Compiler-source projection byte count differs")
    raw = path.read_bytes()
    need(sha(raw) == UPSTREAM_SHA256 and git_blob(raw) == UPSTREAM_GIT_BLOB,
         "External compiler-source projection differs from its fixed reviewed identity")
    value = js(raw)
    need(len(value) == 2225 and all(k.endswith(".lean") for k in value),
         "Compiler-source projection domain differs")
    return value


def retained_proof_review(e, upstream):
    """Exact frozen roots/scope and fresh/compiler/import/audit blocks, unchanged."""
    p, source = P, SOURCE
    roots = {p["package"] + "." + leaf: h for leaf, h in p["sources"].items()}
    audits = [p["package"] + ".Audit", p["package"] + ".Check"]
    plan = e.json("plan.json")
    need(plan["base"] == p["base"] and plan["comparison_base"] == p["base"],
         "Breaking plan differs from its fixed retained-selection parent")
    need(plan["source_commit"] == source and plan["action"] == p["action"] and plan["whole_project"] is False, "Plan source/action/scope mismatch")
    need(set(plan["roots"]) == roots.keys() and len(plan["roots"]) == len(roots), "Plan roots differ from reviewed contribution")
    need(plan["roots"][-1] == audits[-1] and plan["audits"] == audits, "Expanded Check must be last, after exact audit scope")
    need(plan["source_sha256"] == roots, "Planned sources differ from independent source review")
    need(e.json("run-plan.json") == plan, "Incremental plan differs")
    scope = e.json("scope.json")
    need(scope == {"source_commit": source, "contribution": p["manifest"], "contribution_sha256": p["manifest_sha256"], "plan": plan}, "Scope receipt differs from reviewed manifest")
    fresh = e.json("fresh-summary.json")
    need(fresh["source_commit"] == source and fresh["required_roots"] == plan["roots"], "Fresh scope mismatch")
    need(fresh["status"] == "fresh-compiler-pass-review-required" and fresh["exit_code"] == 0 and
         fresh["all_source_and_compiled_inputs_stable"] is True and fresh["memory_mib"] == 8192, "Fresh compiler did not pass under reviewed resource/input checks")
    identity = fresh["compiler_identity"]
    need(sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI, "Compiler/configuration ABI differs from reviewed checkpoint")
    need(identity["platform"] == "Linux" and identity["architecture"] == "x86_64", "Unexpected compiler platform")
    need(identity["configuration"] == {k: COMMON[k] for k in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}, "Compiler configuration hashes changed")
    incremental = e.json("run-summary.json")
    need(incremental["plan"] == plan and incremental["identity"] == identity and
         incremental["status"] == "incremental-build-passed" and incremental["exit_code"] == 0, "Current incremental dependency build missing or mismatched")
    sources = e.shards("source-inputs", source)
    compiled = e.shards("compiled-inputs", source)
    expected_sources = {**COMMON, **INHERITED_SOURCES}
    expected_sources[p["manifest"]] = p["manifest_sha256"]
    for module, digest in roots.items():
        path = module.replace(".", "/") + ".lean"
        expected_sources[path] = digest
        need(sha(e.read("sources/" + path)) == digest, f"Exported source changed since independent contract review: {path}")
    if upstream is not None:
        external_sources = js(upstream.read_bytes())
        need(all(expected_sources[k] == external_sources[k] for k in expected_sources.keys() & external_sources.keys()),
             "External source map conflicts with independently reviewed fixed profiles")
        expected_sources.update(external_sources)
    for path, digest in expected_sources.items():
        need(sources.get(path) == digest, f"Source input differs from reviewed source closure: {path}")
    strict = e.json("run-strict-results.json")
    records = strict["records"]
    by_module = {r["module"]: r for r in records}
    need(len(records) == len(by_module) and by_module.keys() == roots.keys() and strict["audits"] == audits, "Fresh receipt inventory differs")
    need(records[-1]["module"] == audits[-1], "Independent expanded Check was not executed last")
    companions = e.json("dependency-companions.json")
    need(companions["source_commit"] == source and companions["required_output_parts"] == list(PARTS)
         and companions["modules"].keys() == roots.keys(), "Dependency companion scope differs")
    outputs = {}
    private_prefix = repo_prefix = None
    for module, r in by_module.items():
        stem = module.replace(".", "/")
        need(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True,
             f"Fresh root did not pass: {module}")
        need(r["source_sha256"] == roots[module] and r["compiler_sha256"] == identity["compiler_sha256"], f"Fresh source/compiler identity mismatch: {module}")
        command = r["compiler_command"]
        need(command == r["command"] and len(command) == 9 and
             command[1:4] == ["-DwarningAsError=true", "-j1", "-M8192"] and command[4] == "-o" and command[6] == "-i", f"Unreviewed compiler command: {module}")
        need(command[5].endswith("/strict/" + stem + ".olean") and command[7] == command[5][:-6] + ".ilean"
             and command[8].endswith("/" + stem + ".lean"), f"Compiler source/output paths differ: {module}")
        private = command[5][:-len(stem + ".olean")]
        repo = command[8][:-len(stem + ".lean")]
        need(private_prefix in (None, private) and repo_prefix in (None, repo), "Fresh roots used different workspaces")
        private_prefix, repo_prefix = private, repo
        expected = {"strict/" + stem + part: sha(e.read("outputs/" + stem + part)) for part in PARTS}
        need(r["outputs_sha256"] == expected, f"Fresh six-part output receipts differ: {module}")
        outputs.update({private + name[len("strict/"):]: digest for name, digest in expected.items()})
        need(sha(e.read("logs/" + module + ".log")) == r["log_sha256"], f"Fresh compiler log changed: {module}")
    need({n for n in e.members if n.startswith("outputs/")} ==
         {"outputs/" + m.replace(".", "/") + part for m in roots for part in PARTS}, "Unexpected or missing owned output artifact")
    seen = set()
    for module, r in by_module.items():
        imports = normalized_imports(r["imports_sha256"], repo_prefix)
        actual_oleans = {name for name in imports if name.endswith(".olean")}
        need(companions["modules"][module].keys() == actual_oleans, f"Companion import census differs: {module}")
        for name, digest in imports.items():
            owner = owned_dependency(name, digest, roots, private_prefix, outputs, seen)
            original = (repo_prefix + ".lake/build/lib/lean/" + name[len(private_prefix):]) if name.startswith(private_prefix) and not owner else name
            need((outputs if owner else compiled).get(name if owner else original) == digest, f"Actual import absent from matching fresh output/input census: {name}")
            if not name.endswith(".olean"):
                continue
            parts = companions["modules"][module][name]
            need(parts.keys() == set(PARTS), f"Incomplete companion keys: {name}")
            for suffix in PARTS:
                detail = parts[suffix]
                companion = name[:-6] + suffix
                inherited = original[:-6] + suffix
                expected_hash = outputs.get(companion) if owner else compiled.get(inherited)
                if detail is None:
                    need(expected_hash is None, f"Present companion falsely reported absent: {companion}")
                else:
                    need(detail["path"] == companion and detail["sha256"] == expected_hash and detail["bytes"] >= 0,
                         f"Companion identity differs from actual dependency census: {companion}")
        seen.add(module)
    audit = audit_review(e.read("logs/" + audits[0] + ".log"), p)
    return {"compiler_identity": identity, "audit": audit,
            "fresh_roots": list(by_module), "source_input_count": len(sources),
            "compiled_input_count": len(compiled), "repo_prefix": repo_prefix,
            "private_prefix": private_prefix,
            "expanded_contract": p["package"] + "." + p["contract"]}


def review(archive, context, job_log, upstream):
    required_source_map(upstream)
    need(job_log.stat().st_size <= 128 * 1024**2, "Job log exceeds bounded input")
    log = job_log.read_bytes()
    verified = external_context(context, log)
    artifact = context["artifacts"]["evidence"]
    need(archive.stat().st_size == artifact["size_in_bytes"],
         "Evidence ZIP size differs from authenticated API metadata")
    e = Evidence(archive, artifact["digest"].removeprefix("sha256:"))
    try:
        need(e.inventory["source_commit"] == SOURCE, "Evidence inventory source differs")
        identity = recovery_identity(e, context, verified)
        core = retained_proof_review(e, upstream)
        phases = phase_and_quiescence(e, identity, verified, core)
        bootstrap = bootstrap_review(e.json(RECOVERY + "bootstrap.json"), context["bootstrap"],
                                     core["compiler_identity"], verified["lines"])
        return {
            "schema": "trine-breaking-recovery-evidence-review/v1",
            "status": "recovery-evidence-integrity-and-executed-audit-pass",
            "profile": PROFILE, "repository": REPOSITORY,
            "source_commit": SOURCE, "comparison_base": BASE, "action": P["action"],
            "run_id": verified["run_id"], "run_attempt": verified["run_attempt"],
            "job_id": context["job"]["id"], "run_conclusion": "success",
            "job_conclusion": "success", "artifact_id": artifact["id"],
            "artifact_sha256": artifact["digest"], "artifact_bytes": artifact["size_in_bytes"],
            "control_commit": verified["control_commit"], "event_commit": verified["event_commit"],
            "workflow_sha256": WORKFLOW_SHA256, "helper_sha256": HELPER_SHA256,
            "independent_context_sha256": sha(json.dumps(context, sort_keys=True).encode()),
            "complete_job_log_sha256": sha(log), "complete_job_log_bytes": len(log),
            "final_gate_source": "unique post-upload JSON emitted in authenticated completed job log",
            "final_gate": verified["final"],
            "post_upload_final_json_claimed_in_zip": False,
            "phase_and_quiescence": phases, "bootstrap": bootstrap,
            "original_checkpoint_pin_interpretation": "unchanged fallback configuration only",
            "compiler_identity": core["compiler_identity"], "audit": core["audit"],
            "fresh_roots": core["fresh_roots"], "fresh_output_parts_per_root": list(PARTS),
            "fresh_output_count": len(ROOTS) * len(PARTS),
            "source_input_count": core["source_input_count"],
            "compiled_input_count": core["compiled_input_count"],
            "source_map_sha256": UPSTREAM_SHA256, "source_map_lean_entries": 2225,
            "original_citation_map_sha256": CITATION_MAP_SHA256,
            "frozen_checker_sha256": FROZEN,
            "expanded_contract": core["expanded_contract"],
            "contract_source_identity": "exact original independently reviewed bytes; freshly elaborated after exhaustive audit",
            "checkpoint_artifact_separate_from_bounded_evidence": True,
            "checkpoint_downloaded_or_unpacked_by_this_checker": False,
            "acceptance": "compiler/evidence review only; combine with independent mathematical and original-contract source review",
            "blueprint_status_changed": False,
        }
    finally:
        e.zip.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--context", type=Path, required=True,
                        help="Independent authenticated GitHub run/job/control/artifact/bootstrap context")
    parser.add_argument("--job-log", type=Path, required=True,
                        help="Complete independently authenticated decoded job log, outside the ZIP")
    parser.add_argument("--upstream-sources", type=Path, required=True,
                        help="Exact independently reviewed 2225-Lean compiler-source projection")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(args.context.stat().st_size <= 4 * 1024**2, "External context exceeds bounded input")
    need(args.job_log.stat().st_size <= 128 * 1024**2, "Job log exceeds bounded input")
    result = review(args.archive, js(args.context.read_bytes()), args.job_log, args.upstream_sources)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: result[k] for k in
                     ("status", "profile", "source_commit", "run_id", "job_id",
                      "fresh_roots", "acceptance")}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (Rejected, KeyError, TypeError, ValueError, OSError, zipfile.BadZipFile) as error:
        print(f"Recovery evidence rejected: {error}", file=sys.stderr)
        sys.exit(1)
