#!/usr/bin/env python3
"""Read-only hosted transport for the tested breaking-recovery evidence checker.

This template is deliberately non-runnable until the root reviewer replaces the
literal external-context pin after independent completed-run authentication.
Only fixed-repository GitHub GET routes are available. Signed downloads never
receive GitHub authorization. No Git object, ref, PR or blueprint write exists.
"""
from __future__ import annotations

import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import ssl
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY + "/"
BRANCH = "codex/trine-breaking-evidence-review-20261208-6e3577"
WORKFLOW = ".github/workflows/trine-breaking-evidence-review-6e3577.yml"
SOURCE = "46f2574f762ab1a9e8383428955e9bc66b640f3f"
CONTEXT_PIN = {
    "git_blob": "UNFILLED_CONTEXT_GIT_BLOB",
    "sha256": "UNFILLED_CONTEXT_SHA256",
    "bytes": 0,
}
FILES = {
    "review_trine_breaking_recovery_evidence.py": {
        "git_blob": "0c9ea7028061ea750ef982bc97d93a46fb7c4470",
        "sha256": "a241697000ff44fb3c05c1e2d903fc8f67d3c3b4121053346bcee825602743c6",
        "bytes": 46198,
    },
    "review_trine_breaking_evidence.py": {
        "git_blob": "f3f633ad12d2a19f378c29018ddba5ee99e292a3",
        "sha256": "fb06a13997183c6103a4d1e7c0a41b8000f08d2c5f8affd4bc15ca3cd62e745c",
        "bytes": 29885,
    },
    "review_trine_evidence.py": {
        "git_blob": "ac761816a9a4167f7b99e4182bbc66177068579b",
        "sha256": "bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44",
        "bytes": 29299,
    },
    "compiler-source-map.json": {
        "git_blob": "6c39ccd1895039f211942cc36be870e7f5cdceac",
        "sha256": "512886c560ac28e602f11fefe9a999db23e278fc7abb1065dd23df2416b176f0",
        "bytes": 293280,
    },
}
EVIDENCE_LIMIT = 512 * 1024**2
LOG_LIMIT = 128 * 1024**2
CONTEXT_LIMIT = 256 * 1024
REPORT_LIMIT = 256 * 1024
PART_BYTES = 16 * 1024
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


class Refused(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Refused(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def js(data):
    return json.loads(data, object_pairs_hook=no_duplicates)


def positive(value, label):
    need(type(value) is int and value > 0, "Invalid positive " + label)
    return value


def pinned(value, limit, label):
    need(isinstance(value, dict)
         and re.fullmatch(r"[0-9a-f]{40}", value.get("git_blob", ""))
         and re.fullmatch(r"[0-9a-f]{64}", value.get("sha256", ""))
         and type(value.get("bytes")) is int and 0 < value["bytes"] <= limit,
         "Unfilled or invalid literal " + label + " pin")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def opener():
    return urllib.request.build_opener(
        NoRedirect, urllib.request.HTTPSHandler(context=ssl.create_default_context()))


def api_route(path):
    """This allowlist contains GET-only fixed-repository resources."""
    patterns = (
        r"git/blobs/[0-9a-f]{40}",
        r"actions/runs/[1-9][0-9]*/attempts/[1-9][0-9]*",
        r"actions/jobs/[1-9][0-9]*(?:/logs)?",
        r"actions/artifacts/[1-9][0-9]*(?:/zip)?",
        re.escape("contents/" + WORKFLOW) + r"\?ref=[0-9a-f]{40}",
    )
    need(isinstance(path, str) and any(re.fullmatch(p, path) for p in patterns),
         "Refused non-allowlisted read-only API route")
    return API + path


def api_open(path):
    url = api_route(path)
    token = os.environ.get("GH_TOKEN", "")
    need(token, "Read-only GitHub token is required for fixed API reads")
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "trine-readonly-review-6e3577",
               "Accept-Encoding": "identity"}
    request = urllib.request.Request(url, headers=headers, method="GET")
    return opener().open(request, timeout=30)


def api_json(path, limit=1024 * 1024):
    try:
        with api_open(path) as response:
            need(response.status == 200, "Unexpected API status")
            body = response.read(limit + 1)
    except urllib.error.HTTPError as error:
        raise Refused("Fixed GitHub JSON API read failed with HTTP " + str(error.code)) from None
    except urllib.error.URLError:
        raise Refused("Fixed GitHub JSON API transport failed") from None
    need(len(body) <= limit, "API JSON response exceeds bound")
    return js(body)


def signed_location(path):
    """Only this initial fixed-host request receives Authorization."""
    try:
        with api_open(path) as response:
            raise Refused("Expected an explicit GitHub signed-download redirect")
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), "GitHub download redirect unavailable")
        location = error.headers.get("Location")
        error.close()
        need(isinstance(location, str), "Download redirect lacks Location")
        return location
    except urllib.error.URLError:
        raise Refused("Fixed GitHub download API transport failed") from None


def signed_url(url):
    parsed = urllib.parse.urlsplit(url)
    host = parsed.hostname or ""
    allowed = (
        host.endswith(".blob.core.windows.net")
        or host.endswith(".githubusercontent.com")
        or re.fullmatch(r"[a-z0-9.-]+\.s3(?:[.-][a-z0-9-]+)?\.amazonaws\.com", host)
    )
    need(parsed.scheme == "https" and parsed.username is None and parsed.password is None
         and parsed.port in (None, 443) and not parsed.fragment and allowed,
         "Signed download host or HTTPS policy differs")
    return url


def download(path, target, expected_size, expected_digest, limit, seconds):
    positive(expected_size, "download size")
    need(expected_size <= limit and re.fullmatch(r"[0-9a-f]{64}", expected_digest),
         "Download size/digest exceeds fixed bound")
    location = signed_location(path)
    started = time.monotonic()
    # A completely new request is constructed for every signed redirect.
    # There is no Authorization/Cookie header and no cookie jar in this opener.
    for _ in range(6):
        location = signed_url(location)
        request = urllib.request.Request(
            location, headers={"User-Agent": "trine-readonly-review-6e3577",
                               "Accept-Encoding": "identity"}, method="GET")
        try:
            response = opener().open(request, timeout=30)
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                code = error.code
                error.close()
                raise Refused("Signed download failed with HTTP " + str(code)) from None
            next_location = error.headers.get("Location")
            error.close()
            need(isinstance(next_location, str), "Signed redirect lacks Location")
            location = urllib.parse.urljoin(location, next_location)
            continue
        except urllib.error.URLError:
            raise Refused("Signed download transport failed") from None
        with response:
            need(response.status == 200, "Unexpected signed body status")
            encoding = response.headers.get("Content-Encoding", "identity")
            need(encoding in ("", "identity"), "Signed body unexpectedly applies content encoding")
            length = response.headers.get("Content-Length")
            if length is not None:
                need(length.isdigit() and int(length) == expected_size,
                     "Signed body Content-Length differs")
            count, digest = 0, hashlib.sha256()
            with target.open("xb") as output:
                while True:
                    need(time.monotonic() - started <= seconds, "Bounded download timed out")
                    block = response.read(min(1024 * 1024, limit - count + 1))
                    if not block:
                        break
                    count += len(block)
                    need(count <= expected_size and count <= limit, "Signed body exceeds bound")
                    digest.update(block)
                    output.write(block)
            need(count == expected_size and digest.hexdigest() == expected_digest,
                 "Downloaded bytes differ from independently authenticated context")
            return {"bytes": count, "sha256": digest.hexdigest()}
    raise Refused("Too many signed download redirects")


def fetch_blob(pin, target, limit):
    pinned(pin, limit, "input")
    value = api_json("git/blobs/" + pin["git_blob"])
    need(value["encoding"] == "base64" and value["sha"] == pin["git_blob"],
         "Git blob API identity differs")
    data = base64.b64decode(value["content"].replace("\n", ""), validate=True)
    need(len(data) == pin["bytes"] and sha(data) == pin["sha256"]
         and blob_sha(data) == pin["git_blob"], "Pinned Git blob bytes differ")
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        stream.write(data)
    return data


def equal_fields(actual, expected, names, label):
    for name in names:
        need(name in actual and name in expected and actual[name] == expected[name],
             "Fresh API field differs: " + label + "." + name)


def compare_run(actual, expected, primary):
    fields = ["id", "run_attempt", "head_sha", "path", "event", "status", "conclusion"]
    if primary:
        fields.append("head_branch")
    equal_fields(actual, expected, fields, "run")
    need(actual["status"] == "completed" and actual["conclusion"] == "success",
         "Proof or bootstrap run is not a completed success")
    need(actual["head_repository"]["full_name"] == expected["head_repository"]["full_name"] == REPOSITORY,
         "Run head repository differs")
    if primary:
        need(actual["repository"]["full_name"] == expected["repository"]["full_name"] == REPOSITORY,
             "Run repository differs")


def compare_job(actual, expected, primary):
    equal_fields(actual, expected, ["id", "run_id", "run_attempt", "head_sha", "name", "status", "conclusion"], "job")
    need(actual["status"] == "completed" and actual["conclusion"] == "success",
         "Proof or bootstrap job is not a completed success")
    if primary:
        for name in REQUIRED_STEPS:
            left = [x for x in actual["steps"] if x["name"] == name]
            right = [x for x in expected["steps"] if x["name"] == name]
            need(len(left) == len(right) == 1, "Required API step missing or duplicated")
            fields = ["name", "number", "status", "conclusion"]
            if name == FINAL_STEP:
                fields += ["started_at", "completed_at"]
            equal_fields(left[0], right[0], fields, "step")
            need(left[0]["status"] == "completed" and left[0]["conclusion"] == "success",
                 "Required actual step did not succeed")


def compare_artifact(actual, expected):
    equal_fields(actual, expected, ["id", "name", "size_in_bytes", "digest", "expired"], "artifact")
    equal_fields(actual["workflow_run"], expected["workflow_run"], ["id", "head_sha"], "artifact.workflow_run")
    need(actual["expired"] is False, "Required artifact has expired")


def authenticate_context(context):
    need(context["schema"] == "trine-breaking-recovery-external-context/v1"
         and context["repository"] == REPOSITORY and context["source_commit"] == SOURCE,
         "Wrong independently pinned external context")
    need(context["authentication"]["source"] == "independent-github-api-and-completed-job-log"
         and context["authentication"]["archive_fields_used_as_authority"] is False,
         "Context does not state the independent authentication boundary")
    run, job = context["run"], context["job"]
    run_id = positive(run["id"], "run")
    attempt = positive(run["run_attempt"], "attempt")
    job_id = positive(job["id"], "job")
    need(job["run_id"] == run_id and job["run_attempt"] == attempt
         and context["job_log"]["run_id"] == run_id
         and context["job_log"]["run_attempt"] == attempt
         and context["job_log"]["job_id"] == job_id,
         "Context job/log does not bind the exact run and attempt")
    actual_run = api_json(f"actions/runs/{run_id}/attempts/{attempt}")
    actual_job = api_json(f"actions/jobs/{job_id}")
    compare_run(actual_run, run, True)
    compare_job(actual_job, job, True)
    evidence, checkpoint = context["artifacts"]["evidence"], context["artifacts"]["checkpoint"]
    need(evidence["id"] != checkpoint["id"], "Checkpoint cannot substitute for proof evidence")
    for value in (evidence, checkpoint):
        artifact_id = positive(value["id"], "artifact")
        need(value["workflow_run"]["id"] == run_id
             and value["workflow_run"]["head_sha"] == run["head_sha"],
             "Context artifact does not bind the proof run/head")
        compare_artifact(api_json(f"actions/artifacts/{artifact_id}"), value)
    need(evidence["name"] == "trine-breaking-recovery-evidence-" + SOURCE + "-" + str(attempt)
         and checkpoint["name"] == "lean-checkpoint-" + str(attempt),
         "Evidence/checkpoint artifact names differ")
    for value in (evidence, checkpoint):
        need(isinstance(value["digest"], str)
             and re.fullmatch(r"sha256:[0-9a-f]{64}", value["digest"]), "Malformed API artifact digest")
    bootstrap = context["bootstrap"]
    if bootstrap["kind"] == "reviewed-portable-checkpoint":
        old_run, old_job, old_artifact = bootstrap["run"], bootstrap["job"], bootstrap["artifact"]
        old_id = positive(old_run["id"], "bootstrap run")
        old_attempt = positive(old_run["run_attempt"], "bootstrap attempt")
        old_job_id = positive(old_job["id"], "bootstrap job")
        old_artifact_id = positive(old_artifact["id"], "bootstrap artifact")
        compare_run(api_json(f"actions/runs/{old_id}/attempts/{old_attempt}"), old_run, False)
        compare_job(api_json(f"actions/jobs/{old_job_id}"), old_job, False)
        compare_artifact(api_json(f"actions/artifacts/{old_artifact_id}"), old_artifact)
    else:
        need(bootstrap["kind"] == "actions-cache", "Unknown bootstrap transport")
    # Only metadata is read for either portable checkpoint. No checkpoint /zip
    # route is passed to download() anywhere in this program.
    return {"proof_run": run_id, "proof_attempt": attempt, "proof_job": job_id,
            "evidence_artifact": evidence["id"], "checkpoint_metadata_only": checkpoint["id"]}


def launch_identity():
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_HEAD_REF") == BRANCH
         and os.environ.get("GITHUB_EVENT_NAME") == "pull_request",
         "Wrong owned read-only review execution")
    expected_helper = os.environ.get("REVIEW_HELPER_SHA256", "")
    need(re.fullmatch(r"[0-9a-f]{64}", expected_helper)
         and sha(Path(__file__).read_bytes()) == expected_helper,
         "Actual loaded launcher differs from workflow pin")
    control = os.environ.get("REVIEW_CONTROL_COMMIT", "")
    need(re.fullmatch(r"[0-9a-f]{40}", control), "Actual review workflow control commit missing")
    workflow = api_json("contents/" + WORKFLOW + "?ref=" + control)
    need(workflow["path"] == WORKFLOW and workflow["encoding"] == "base64", "Actual review workflow path differs")
    data = base64.b64decode(workflow["content"].replace("\n", ""), validate=True)
    need(blob_sha(data) == workflow["sha"], "Actual review workflow Git bytes differ")
    return {"repository": REPOSITORY, "review_run_id": os.environ["GITHUB_RUN_ID"],
            "review_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "actual_control_commit": control, "event_commit": os.environ["GITHUB_SHA"],
            "workflow_ref": os.environ["GITHUB_WORKFLOW_REF"],
            "actual_workflow_blob": workflow["sha"], "actual_workflow_sha256": sha(data),
            "actual_launcher_sha256": expected_helper}


def emit_report(data):
    need(0 < len(data) <= REPORT_LIMIT, "Complete checker report exceeds inline review bound")
    chunks = [data[i:i + PART_BYTES] for i in range(0, len(data), PART_BYTES)]
    manifest = {"schema": "trine-breaking-recovery-review-inline/v1",
                "name": "recovery-evidence-review.json", "bytes": len(data),
                "sha256": sha(data), "chunks": len(chunks), "chunk_bytes": PART_BYTES,
                "reconstruction": "strict base64 decode each ordered part; concatenate bytes without separator"}
    print("TRINE_BREAKING_RECOVERY_REVIEW_MANIFEST " + json.dumps(manifest, sort_keys=True))
    for index, chunk in enumerate(chunks):
        value = {"index": index, "bytes": len(chunk), "sha256": sha(chunk),
                 "base64": base64.b64encode(chunk).decode("ascii")}
        print("TRINE_BREAKING_RECOVERY_REVIEW_PART " + json.dumps(value, sort_keys=True))
    print("TRINE_BREAKING_RECOVERY_REVIEW_END " + json.dumps(
        {"sha256": sha(data), "bytes": len(data), "chunks": len(chunks)}, sort_keys=True))
    return manifest


def main():
    # Validate these literal pins before any network request or context inference.
    pinned(CONTEXT_PIN, CONTEXT_LIMIT, "completed-run external context")
    for value in FILES.values():
        pinned(value, 512 * 1024, "tested source")
    execution = launch_identity()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    need(runner_temp.is_dir(), "Hosted runner temporary directory is unavailable")
    output = runner_temp / "trine-breaking-evidence-review-output-6e3577"
    need(not output.exists(), "Refusing to overwrite an existing review output directory")
    with tempfile.TemporaryDirectory(prefix="trine-breaking-review-") as directory:
        work = Path(directory)
        context_path = work / "independent-context.json"
        context_bytes = fetch_blob(CONTEXT_PIN, context_path, CONTEXT_LIMIT)
        context = js(context_bytes)
        authenticated = authenticate_context(context)
        for name, value in FILES.items():
            fetch_blob(value, work / name, 512 * 1024)
        log_path, archive = work / "complete-proof-job.log", work / "proof-evidence.zip"
        log = context["job_log"]
        log_receipt = download(f"actions/jobs/{authenticated['proof_job']}/logs", log_path,
                               log["bytes"], log["sha256"], LOG_LIMIT, 300)
        # Raw bytes, including any UTF-8 BOM, are never stripped or normalized.
        evidence = context["artifacts"]["evidence"]
        artifact_receipt = download(f"actions/artifacts/{authenticated['evidence_artifact']}/zip", archive,
                                    evidence["size_in_bytes"], evidence["digest"][7:],
                                    EVIDENCE_LIMIT, 900)
        report_path = work / "recovery-evidence-review.json"
        environment = os.environ.copy()
        for name in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
                     "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL"):
            environment.pop(name, None)
        argv = [sys.executable, str(work / "review_trine_breaking_recovery_evidence.py"),
                str(archive), "--context", str(context_path), "--job-log", str(log_path),
                "--upstream-sources", str(work / "compiler-source-map.json"),
                "--output", str(report_path)]
        subprocess.run(argv, cwd=work, env=environment, check=True, timeout=300)
        need(report_path.is_file() and not report_path.is_symlink()
             and 0 < report_path.stat().st_size <= REPORT_LIMIT,
             "Checker did not produce a complete bounded report")
        report_bytes = report_path.read_bytes()
        report = js(report_bytes)
        need(report["status"] == "recovery-evidence-integrity-and-executed-audit-pass"
             and report["profile"] == "index-two-breaking-recovery-v6"
             and report["source_commit"] == SOURCE
             and report["run_id"] == authenticated["proof_run"]
             and report["run_attempt"] == authenticated["proof_attempt"]
             and report["job_id"] == authenticated["proof_job"]
             and report["artifact_id"] == authenticated["evidence_artifact"]
             and report["artifact_sha256"] == evidence["digest"]
             and report["blueprint_status_changed"] is False,
             "Complete checker output identity/status differs")
        output.mkdir()
        (output / "recovery-evidence-review.json").write_bytes(report_bytes)
        (output / "independent-context.json").write_bytes(context_bytes)
        provenance = {
            "schema": "trine-breaking-readonly-review-execution/v1",
            "state": "CHECKER_REPORT_CREATED_NOT_MATHEMATICAL_ACCEPTANCE",
            "observed_at_utc": datetime.now(timezone.utc).isoformat(),
            "execution": execution, "authenticated_proof": authenticated,
            "context_pin": CONTEXT_PIN, "tested_source_pins": FILES,
            "complete_job_log": log_receipt, "proof_evidence_zip": artifact_receipt,
            "report": {"bytes": len(report_bytes), "sha256": sha(report_bytes)},
            "checkpoint_downloaded": False, "git_writes": False, "pr_writes": False,
            "blueprint_changes": False, "new_mathematical_acceptance": False,
            "signed_downloads_have_authorization": False,
        }
        (output / "launcher-provenance.json").write_text(json.dumps(provenance, indent=2, sort_keys=True) + "\n")
        inline = emit_report(report_bytes)
        (output / "inline-report-manifest.json").write_text(json.dumps(inline, indent=2, sort_keys=True) + "\n")
        print("TRINE_BREAKING_READONLY_REVIEW_EXECUTION " + json.dumps(provenance, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (Refused, KeyError, TypeError, ValueError, OSError,
            subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        # All signed-URL transport errors are sanitized at the download boundary.
        print("Read-only evidence review refused: " + str(error), file=sys.stderr)
        sys.exit(1)
