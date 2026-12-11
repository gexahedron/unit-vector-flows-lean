#!/usr/bin/env python3
"""Read-only receipt verification for one pinned successful cylindrical3 run.

The original readable archive, inherited records, and full job log stay
inside the ephemeral runner. Only the unchanged verifier's JSON output and
bounded derived hashes/counts are eligible for the explicit result artifact.
No Lean, Lake, compiler, cache, Git ref, or source mutation is performed.
"""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
PROOF = "6540fc04d579afebb498ac37bb09cf26bb2c489b"
PARENT = "4039a3e9cb05f9c1acd54f50a9dd1755543e23c2"
RUN = 48724606793
ATTEMPT = 1
JOB = 149778978874
PRODUCER = "1333ba145e126994574cb17a7ac01a3687eb0570"
BRANCH = "validation/continuation-original-cylindrical-directional-repair3-6e96"
WORKFLOW = ".github/workflows/original-cylindrical-directional-reviewed-cache-6e96.yml"
WORKFLOW_SHA = "36021964b5afb1c4ae4de1f9e1f1ddf49dd63dcd725e37589e98def46f22d40b"
WRAPPER_REF = "7b06a54c696ca738561f1b9fb732bbedd0932098"
WRAPPER_PATH = "docs/research/continuation-readout-retention-6e96/cylindrical3-487246-readable-review-candidate/verify-hosted-original-cylindrical-directional-readable-6540fc04-48724606793.py"
WRAPPER_SHA = "1c77900b34654ffb9c3b2eedc89bf438bb4b8cdfa89a2dc7280e1d03c53d59ce"
WRAPPER_BYTES = 15709
PARSER_PATH = "docs/validation/continuation-original-cylindrical-directional-6e96/source-promotion/verify_original_cylindrical_directional_audit_records.py"
PARSER_SHA = "d5087a9b30d678f3fc640bfa3d22c399f1dfb729d74b0cd451cee2f0b14e9139"
PARSER_BYTES = 16031
ARTIFACT_NAME = "original-cylindrical-directional-readable-1"

# Exact terminal pins were read from the completed successful original run,
# its artifact API, and the hash-exact printed index/full job. They are fixed
# here for review; no lookup, prediction, or fallback substitutes for them.
TERMINAL = {
    "artifact_id": 16491683752,
    "artifact_bytes": 1821808,
    "artifact_sha256": "c39fe4817de87b12e1714fa37f1f5b723a246a49a0610fe23bf501aee28c5910",
    "index_sha256": "d13a850832f8735b6a88d090873efa7b6cc03c3a302749e4aa9b83a6d0fd5845",
    "zip_member_count": 22,
    "indexed_file_count": 21,
    "job_log_bytes": 690208,
    "job_log_sha256": "86a495c0fb8ca4e441a942a82628ab0433c250b9ca4b63a47bc33e652a8b2df5"
}
REQUIRED_STEPS = (
    "Verify the immutable proof checkout",
    "Install the pinned Lean toolchain",
    "Test build infrastructure",
    "Compute compatible cache key",
    "Plan this contribution",
    "Verify the exact portable checkpoint producer",
    "Download and authenticate the portable checkpoint",
    "Restore the authenticated portable checkpoint",
    "Verify restored source and exact consumer admission",
    "Restore locked package sources and official mathlib cache",
    "Incremental build and scoped fresh checks",
    "Collect this hosted run's readable original-cylindrical-directional evidence",
    "Upload this hosted run's readable original-cylindrical-directional evidence",
    "Preserve incremental progress, including failed builds",
    "Package a portable checkpoint and complete logs",
    "Upload checkpoint",
)
FLOOR = 5 * 1024 * 1024
MAX_API = 8 * 1024 * 1024
MAX_ZIP = 8 * 1024 * 1024
MAX_TEXT = 128 * 1024 * 1024

def require(test, label):
    if not test:
        raise ValueError(label)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def is_digest(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None

def check_terminal_pins():
    require(all(isinstance(TERMINAL[k], int) and TERMINAL[k] > 0
        for k in ("artifact_id", "artifact_bytes", "zip_member_count",
                  "indexed_file_count", "job_log_bytes")),
        "INACTIVE: terminal integer pins are not populated")
    require(all(is_digest(TERMINAL[k])
        for k in ("artifact_sha256", "index_sha256", "job_log_sha256")),
        "INACTIVE: terminal hash pins are not populated")
    require(TERMINAL["artifact_bytes"] <= MAX_ZIP and
        TERMINAL["job_log_bytes"] <= MAX_TEXT and
        TERMINAL["zip_member_count"] == TERMINAL["indexed_file_count"] + 1,
        "Terminal size/inventory pins are inconsistent")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def bounded_read(response, limit):
    data = response.read(limit + 1)
    require(len(data) <= limit, "HTTP response exceeded its reviewed limit")
    return data

def api_bytes(path, limit=MAX_API, redirected=False):
    require(path.startswith("/") and "\\" not in path, "Invalid fixed API path")
    token = os.environ["GITHUB_TOKEN"]
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(request, timeout=60) as response:
            require(not redirected, "Expected original GitHub download redirect")
            return bounded_read(response, limit)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308) or not redirected:
            raise
        location = error.headers["Location"]
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and
            parsed.username is None and parsed.password is None,
            "Unsafe original GitHub download redirect")
        # Never forward the repository token to a signed storage URL.
        with urllib.request.urlopen(urllib.request.Request(location), timeout=60) as response:
            return bounded_read(response, limit)

def raw_bytes(ref, path, limit=MAX_API):
    require(re.fullmatch(r"[0-9a-f]{40}", ref) is not None, "Unpinned raw source")
    with urllib.request.urlopen(
        "https://raw.githubusercontent.com/" + REPOSITORY + "/" + ref + "/" + path,
        timeout=60) as response:
        return bounded_read(response, limit)

def write_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(data)

def canonical(name):
    require(isinstance(name, str) and name and "\\" not in name and
        not any(ord(c) < 32 for c in name), "Malformed original ZIP name")
    path = PurePosixPath(name)
    require(path.as_posix() == name and not path.is_absolute() and
        ".." not in path.parts, "Noncanonical original ZIP name")
    return path

def remaining(path, needed):
    require(shutil.disk_usage(path).free >= needed + FLOOR,
        "Insufficient storage for exact originals and 5 MiB reserve")

def main():
    check_terminal_pins()
    checkout = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    clean_env = {k: v for k, v in os.environ.items() if k != "GITHUB_TOKEN"}
    clean_env.update(GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0",
                     PYTHONDONTWRITEBYTECODE="1")
    def git(*arguments):
        return subprocess.check_output(["git", *arguments], cwd=checkout, env=clean_env)
    require(git("rev-parse", "HEAD").decode().strip() == PROOF, "Wrong exact proof checkout")
    require(git("rev-parse", "HEAD^").decode().strip() == PARENT, "Wrong original proof parent")
    require(git("status", "--porcelain") == b"", "Proof checkout is not clean")
    work = Path(os.environ["RUNNER_TEMP"]) / "cylindrical3-receipt-verification-6e96"
    work.mkdir(exist_ok=False)
    packet, result = work / "packet", work / "result"
    packet.mkdir()
    result.mkdir()
    remaining(work, TERMINAL["artifact_bytes"] + TERMINAL["job_log_bytes"] + 4 * MAX_API)

    run_raw = api_bytes(f"/actions/runs/{RUN}/attempts/{ATTEMPT}")
    run = json.loads(run_raw)
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT and
        run["head_sha"] == PRODUCER and run["head_branch"] == BRANCH and
        run["path"] == WORKFLOW and run["event"] == "push" and
        run["status"] == "completed" and run["conclusion"] == "success" and
        run["repository"]["id"] == REPOSITORY_ID and
        run["head_repository"]["id"] == REPOSITORY_ID,
        "Original terminal run authentication failed")
    write_new(packet / "run-api.json", run_raw)

    jobs_raw = api_bytes(f"/actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100")
    jobs = json.loads(jobs_raw)
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
        "Unexpected original job inventory")
    job = jobs["jobs"][0]
    require(job["id"] == JOB and job["run_id"] == RUN and
        job["run_attempt"] == ATTEMPT and job["head_sha"] == PRODUCER and
        job["status"] == "completed" and job["conclusion"] == "success",
        "Original terminal job authentication failed")
    steps = {step["name"]: step for step in job["steps"]}
    require(len(steps) == len(job["steps"]), "Duplicate original step names")
    require(all(name in steps and steps[name]["status"] == "completed" and
        steps[name]["conclusion"] == "success" for name in REQUIRED_STEPS),
        "A required original producer step did not succeed")
    write_new(packet / "jobs-api.json", jobs_raw)

    workflow_raw = raw_bytes(PRODUCER, WORKFLOW)
    require(sha(workflow_raw) == WORKFLOW_SHA, "Original workflow bytes changed")
    write_new(packet / "workflow.yml", workflow_raw)
    job_log = api_bytes(f"/actions/jobs/{JOB}/logs", TERMINAL["job_log_bytes"], redirected=True)
    require(len(job_log) == TERMINAL["job_log_bytes"] and
        sha(job_log) == TERMINAL["job_log_sha256"], "Original full job log differs")
    job_log.decode("utf-8")
    write_new(packet / "original-job.log", job_log)

    artifact_raw = api_bytes(f"/actions/artifacts/{TERMINAL['artifact_id']}")
    artifact = json.loads(artifact_raw)
    producer = artifact["workflow_run"]
    require(artifact["id"] == TERMINAL["artifact_id"] and
        artifact["name"] == ARTIFACT_NAME and artifact["expired"] is False and
        artifact["size_in_bytes"] == TERMINAL["artifact_bytes"] and
        artifact["digest"] == "sha256:" + TERMINAL["artifact_sha256"] and
        producer["id"] == RUN and producer["head_sha"] == PRODUCER and
        producer["repository_id"] == producer["head_repository_id"] == REPOSITORY_ID,
        "Original small-artifact authentication failed")
    write_new(packet / "artifact-api.json", artifact_raw)
    archive = api_bytes(f"/actions/artifacts/{TERMINAL['artifact_id']}/zip",
        TERMINAL["artifact_bytes"], redirected=True)
    require(len(archive) == TERMINAL["artifact_bytes"] and
        sha(archive) == TERMINAL["artifact_sha256"], "Original readable ZIP differs")
    archive_path = packet / f"original-cylindrical-directional-readable-{RUN}-{ATTEMPT}.zip"
    write_new(archive_path, archive)
    readable = packet / "readable"
    readable.mkdir()
    with zipfile.ZipFile(archive_path) as bundle:
        entries = bundle.infolist()
        names = [item.filename for item in entries]
        require(len(names) == len(set(names)) == TERMINAL["zip_member_count"],
            "Original ZIP inventory count differs")
        require("index.json" in names, "Original index is absent")
        for item in entries:
            canonical(item.filename)
            kind = stat.S_IFMT(item.external_attr >> 16)
            require(not item.is_dir() and kind in (0, stat.S_IFREG) and
                not (item.flag_bits & 1), "Nonregular or encrypted original ZIP member")
        total = sum(item.file_size for item in entries)
        require(total <= MAX_TEXT, "Original text archive is too large")
        remaining(work, total + MAX_TEXT)
        index_raw = bundle.read("index.json")
        require(sha(index_raw) == TERMINAL["index_sha256"], "Original index differs")
        index = json.loads(index_raw)
        require(len(index["files"]) == TERMINAL["indexed_file_count"] and
            set(names) == set(index["files"]) | {"index.json"},
            "Original indexed inventory differs")
        for item in entries:
            data = bundle.read(item.filename)
            data.decode("utf-8")
            require(len(data) == item.file_size, "ZIP member length differs")
            if item.filename != "index.json":
                expected = index["files"][item.filename]
                require(len(data) == expected["bytes"] and sha(data) == expected["sha256"],
                    "Original indexed member bytes differ")
            write_new(readable / canonical(item.filename), data)

    wrapper = raw_bytes(WRAPPER_REF, WRAPPER_PATH)
    require(len(wrapper) == WRAPPER_BYTES and sha(wrapper) == WRAPPER_SHA,
        "Approved readable wrapper changed")
    parser = git("show", PROOF + ":" + PARSER_PATH)
    require(len(parser) == PARSER_BYTES and sha(parser) == PARSER_SHA,
        "Approved audit parser changed")
    wrapper_path, parser_path = work / "verified-wrapper.py", work / "verified-parser.py"
    write_new(wrapper_path, wrapper)
    write_new(parser_path, parser)
    with (result / "verification.json").open("xb") as stdout, (work / "verifier-stderr.txt").open("xb") as stderr:
        process = subprocess.run(["python3", str(wrapper_path), "--packet", str(packet),
            "--git-repo", str(checkout), "--audit-parser", str(parser_path)],
            cwd=work, env=clean_env, stdout=stdout, stderr=stderr, check=False, timeout=600)
    require(process.returncode == 0, "Unchanged readable verifier failed; no acceptance")
    output_raw = (result / "verification.json").read_bytes()
    require(len(output_raw) <= MAX_TEXT, "Unexpected verification output size")
    output = json.loads(output_raw)
    require(output["status"] ==
        "PASS-readable-receipt-and-audit-record-consistency-mathematical-review-required" and
        output["run_id"] == RUN and output["attempt"] == ATTEMPT and
        output["producer_commit"] == PRODUCER and output["source_commit"] == PROOF and
        output["artifact_id"] == TERMINAL["artifact_id"] and
        output["artifact_zip_sha256"] == TERMINAL["artifact_sha256"] and
        len(output["fresh_records"]) == 5, "Verifier output scope differs")
    hashes = {
        "original_run_api_sha256": sha(run_raw),
        "original_jobs_api_sha256": sha(jobs_raw),
        "original_artifact_api_sha256": sha(artifact_raw),
        "original_job_log_sha256": sha(job_log),
        "original_workflow_sha256": sha(workflow_raw),
        "original_index_sha256": sha(index_raw),
        "wrapper_sha256": sha(wrapper),
        "parser_sha256": sha(parser),
        "verification_output_sha256": sha(output_raw),
    }
    summary = {
        "schema": "cylindrical3-readonly-hosted-receipt-fallback/v1",
        "status": "PASS-readonly-receipt-verification-mathematical-review-required",
        "source_commit": PROOF, "original_producer_commit": PRODUCER,
        "original_run_id": RUN, "original_attempt": ATTEMPT, "original_job_id": JOB,
        "original_artifact_id": TERMINAL["artifact_id"],
        "original_zip_sha256": TERMINAL["artifact_sha256"],
        "fresh_root_count": len(output["fresh_records"]),
        "copied_file_count": output["original_copied_file_count"],
        "inherited_mapping_count": output["inherited_mapping_count"],
        "distinct_import_receipt_count": output["distinct_import_receipt_count"],
        "audit_status": output["audit"]["status"],
        "verification_output_bytes": len(output_raw),
        "verification_output_sha256": sha(output_raw),
        "qualification": "Read-only execution of the unchanged reviewed checker on authenticated original text receipts. No new compiler replay or independent binary rehash; independent mathematical review still required. Archives, inherited files and full job log remain internal.",
    }
    write_new(result / "input-record-hashes.json",
        (json.dumps(hashes, indent=2, sort_keys=True) + "\n").encode())
    summary_raw = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode()
    write_new(result / "summary.json", summary_raw)
    remaining(work, 0)
    require(git("status", "--porcelain") == b"", "Proof checkout changed")
    print(summary_raw.decode(), end="")

if __name__ == "__main__":
    main()
