#!/usr/bin/env python3
"""Publish one already accepted original Actions ZIP as one Git blob.

Fixed provider identities and both content hashes are checked before the sole
POST. This does not extract, execute or reinterpret the packet, run Lean, create
a tree/commit/ref, change action status, or assert new mathematical acceptance.
"""
import base64
import hashlib
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
API = "https://api.github.com/repos/" + REPO
PROOF = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
RUN, ATTEMPT, JOB = 48502473923, 1, 148999926128
ARTIFACT = 16383541792
ARTIFACT_NAME = "cylindrical-continuation-energy-f3f9-48502473923-1"
ZIP_BYTES = 8157898
ZIP_SHA256 = "0b11a3368b2038845c3313163f463ea58a64ba904ff823d52af72e4571699411"
ZIP_BLOB = "a88a46459d22e4d4b5021373b2c88712dc050ca9"
ACTIVATION_REF = "refs/heads/astra/energy-original-zip-publish-f3f9"
RUN_PATH = "/actions/runs/48502473923"
JOB_PATH = "/actions/jobs/148999926128"
ARTIFACT_PATH = "/actions/artifacts/16383541792"
DOWNLOAD_PATH = ARTIFACT_PATH + "/zip"
BLOB_PATH = "/git/blobs"
READ_PATHS = frozenset((RUN_PATH, JOB_PATH, ARTIFACT_PATH))
JSON_LIMIT = 1024 * 1024
TOKEN = None


class Failure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Failure(message)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(
    urllib.request.ProxyHandler({}), NoRedirect()
)


def headers():
    return {
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "energy-original-zip-publisher-f3f9",
    }


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def api_json(path, body=None):
    require((body is None and path in READ_PATHS) or
            (body is not None and path == BLOB_PATH),
            "API operation outside the fixed allowlist")
    method = "GET" if body is None else "POST"
    request_headers = headers()
    if body is not None:
        request_headers["Content-Type"] = "application/json"
    request = urllib.request.Request(API + path, data=body,
                                     headers=request_headers, method=method)
    with OPENER.open(request, timeout=60) as response:
        require(response.status == (200 if body is None else 201),
                "Unexpected API response status")
        raw = response.read(JSON_LIMIT + 1)
    require(len(raw) <= JSON_LIMIT, "Oversized API response")
    value = json.loads(raw, object_pairs_hook=unique_object)
    require(isinstance(value, dict), "Expected API object")
    return value, hashlib.sha256(raw).hexdigest()


def authenticate_provider():
    run, run_hash = api_json(RUN_PATH)
    require(run.get("id") == RUN and run.get("run_attempt") == ATTEMPT,
            "Run or attempt mismatch")
    require(run.get("head_sha") == PROOF and run.get("event") == "push",
            "Producer source or event mismatch")
    require(run.get("status") == "completed" and
            run.get("conclusion") == "success", "Producer is not successful")
    require(run.get("path") ==
            ".github/workflows/cylindrical-continuation-energy-f3f9.yml" and
            run.get("workflow_id") == 447960851, "Producer workflow mismatch")
    for field in ("repository", "head_repository"):
        item = run.get(field, {})
        require(item.get("id") == REPO_ID and item.get("full_name") == REPO,
                "Producer repository mismatch")

    job, job_hash = api_json(JOB_PATH)
    require(job.get("id") == JOB and job.get("run_id") == RUN and
            job.get("run_attempt") == ATTEMPT and job.get("head_sha") == PROOF,
            "Job source, run or attempt mismatch")
    require(job.get("name") == "check" and job.get("status") == "completed" and
            job.get("conclusion") == "success", "Producer job mismatch")
    steps = job.get("steps")
    require(isinstance(steps, list) and len(steps) <= 100,
            "Invalid producer step inventory")
    for expected in (
        "Verify the exact source and unchanged common controllers",
        "Plan all changed sources and the explicit exhaustive audit",
        "Run the unchanged incremental and fresh owned-root checker",
        "Preserve source-bound logs, receipts, and fresh owned outputs",
        "Publish the original scoped evidence",
    ):
        selected = [step for step in steps if step.get("name") == expected]
        require(len(selected) == 1 and
                selected[0].get("status") == "completed" and
                selected[0].get("conclusion") == "success",
                "Required producer step not successful")

    artifact, artifact_hash = api_json(ARTIFACT_PATH)
    require(artifact.get("id") == ARTIFACT and
            artifact.get("name") == ARTIFACT_NAME and
            artifact.get("size_in_bytes") == ZIP_BYTES and
            artifact.get("digest") == "sha256:" + ZIP_SHA256 and
            artifact.get("expired") is False, "Artifact identity mismatch")
    require(artifact.get("url") == API + ARTIFACT_PATH and
            artifact.get("archive_download_url") == API + DOWNLOAD_PATH,
            "Artifact API endpoint mismatch")
    origin = artifact.get("workflow_run", {})
    require(origin.get("id") == RUN and origin.get("head_sha") == PROOF and
            origin.get("repository_id") == REPO_ID and
            origin.get("head_repository_id") == REPO_ID and
            origin.get("head_branch") ==
            "astra/cylindrical-continuation-energy-20261210-f3f9",
            "Artifact originating workflow mismatch")
    return {"run": run_hash, "job": job_hash, "artifact": artifact_hash}


def validate_storage_url(url):
    require(isinstance(url, str) and 0 < len(url) <= 16384 and
            all(32 < ord(c) < 127 for c in url), "Invalid storage redirect")
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.username is None and
            parsed.password is None and parsed.port in (None, 443) and
            not parsed.fragment, "Invalid storage redirect authority")
    host = parsed.hostname or ""
    require(bool(re.fullmatch(
        r"productionresultssa[a-z0-9]+\.blob\.core\.windows\.net", host)) or
        host == "pipelines.actions.githubusercontent.com",
        "Storage redirect host outside fixed provider allowlist")
    require(parsed.path.startswith("/") and parsed.path != "/",
            "Invalid storage redirect path")


def download_original():
    request = urllib.request.Request(API + DOWNLOAD_PATH, headers=headers())
    try:
        response = OPENER.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Expected artifact archive redirect")
        url = error.headers.get("Location")
        error.close()
    else:
        response.close()
        raise Failure("Artifact archive did not return a redirect")

    # The API credential is never sent to signed object storage. Each subsequent
    # URL must come from the authenticated fixed endpoint or an allowed redirect.
    for hop in range(3):
        validate_storage_url(url)
        request = urllib.request.Request(url, headers={
            "User-Agent": "energy-original-zip-publisher-f3f9",
            "Accept-Encoding": "identity",
        })
        try:
            response = OPENER.open(request, timeout=60)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308),
                    "Artifact storage request failed")
            url = urllib.parse.urljoin(url, error.headers.get("Location", ""))
            error.close()
            continue
        with response:
            require(response.status == 200, "Invalid archive response")
            advertised = response.headers.get("Content-Length")
            require(advertised is None or advertised == str(ZIP_BYTES),
                    "Archive advertised size mismatch")
            raw = response.read(ZIP_BYTES + 1)
        require(len(raw) == ZIP_BYTES, "Archive byte count mismatch")
        require(hashlib.sha256(raw).hexdigest() == ZIP_SHA256,
                "Archive SHA-256 mismatch")
        git_header = b"blob " + str(len(raw)).encode("ascii") + b"\0"
        require(hashlib.sha1(git_header + raw).hexdigest() == ZIP_BLOB,
                "Archive Git blob mismatch")
        return raw
    raise Failure("Too many archive redirects")


def main():
    global TOKEN
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == ACTIVATION_REF and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "Publisher workflow activation context mismatch")
    TOKEN = os.environ.pop("GITHUB_TOKEN", "")
    require(bool(TOKEN), "Missing GitHub workflow token")
    provider_hashes = authenticate_provider()
    raw = download_original()
    body = json.dumps({"encoding": "base64",
                       "content": base64.b64encode(raw).decode("ascii")},
                      separators=(",", ":")).encode("ascii")
    require(len(body) <= 12 * 1024 * 1024, "Blob request exceeds bound")
    # This is the only remote mutation in the entire program.
    result, response_hash = api_json(BLOB_PATH, body)
    require(result.get("sha") == ZIP_BLOB and
            result.get("url") == API + BLOB_PATH + "/" + ZIP_BLOB,
            "Created Git blob identity mismatch")
    receipt = {
        "schema": "energy-original-zip-git-blob-publication-f3f9/v1",
        "status": "exact-original-zip-blob-created",
        "repository": REPO, "producer_source": PROOF,
        "producer_run": RUN, "producer_attempt": ATTEMPT, "producer_job": JOB,
        "artifact_id": ARTIFACT, "artifact_name": ARTIFACT_NAME,
        "bytes": ZIP_BYTES, "sha256": ZIP_SHA256, "git_blob_sha1": ZIP_BLOB,
        "fresh_provider_response_sha256": provider_hashes,
        "create_blob_response_sha256": response_hash,
        "publisher_run_id": os.environ.get("GITHUB_RUN_ID"),
        "publisher_commit": os.environ.get("GITHUB_SHA"),
        "remote_mutations": ["POST " + API + BLOB_PATH],
        "tree_commit_or_ref_changes": False, "new_mathematical_acceptance": False,
    }
    print("ENERGY_ORIGINAL_ZIP_BLOB_RECEIPT " +
          json.dumps(receipt, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Never print a signed URL, HTTP response body, or credential-bearing
        # request. Failure creates no successful receipt; a POST is not retried.
        message = str(error) if isinstance(error, Failure) else type(error).__name__
        print("ENERGY_ORIGINAL_ZIP_BLOB_FAILURE " +
              json.dumps({"error": message}), file=sys.stderr)
        sys.exit(1)
