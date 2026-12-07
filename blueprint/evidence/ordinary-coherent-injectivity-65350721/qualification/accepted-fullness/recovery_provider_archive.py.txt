#!/usr/bin/env python3
"""Read-only provider and archive authentication for the recovered verifier.

This is a newly reviewed implementation, not a byte recovery of the lost
checker. Provider responses must be independently fetched raw GitHub REST JSON.
No workflow conclusion alone is treated as mathematical acceptance. This
module neither executes archived code nor extracts files nor emits a PASS.
"""

import datetime
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
PULL_REQUEST = 31
HEAD_BRANCH = "codex/native-local-fullness-verification-20261206-e553"
BASE_BRANCH = "codex/base-conservation-verification-20261206-33b22"
# Independently reviewed original verification base, present in genuine saved
# run metadata and raw runtime-merge parents. A live PR payload is not its pin.
WORKFLOW_BASE_COMMIT = "e18f88e6150a6571de970f157c3f5c55c36e404b"
WORKFLOW_PATH = ".github/workflows/native-local-fullness-validation.yml"
API = "https://api.github.com/repos/" + REPOSITORY
WEB = "https://github.com/" + REPOSITORY
MANIFEST = "manifest.json"
CANDIDATE = "native-local-fullness-acceptance-candidate.json"
CHUNK = 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def json_unique(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def _identity(value):
    return {
        "device": value.st_dev,
        "inode": value.st_ino,
        "bytes": value.st_size,
        "mtimeNs": value.st_mtime_ns,
        "ctimeNs": value.st_ctime_ns,
    }


def _open_regular(path):
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stat.S_ISREG(os.fstat(descriptor).st_mode),
                "Input is not a regular file: " + str(path))
        return os.fdopen(descriptor, "rb")
    except BaseException:
        os.close(descriptor)
        raise


def _unchanged_path(path, identity):
    current = Path(path).lstat()
    require(stat.S_ISREG(current.st_mode) and _identity(current) == identity,
            "Input changed or was replaced: " + str(path))


def _read_regular(path):
    with _open_regular(path) as stream:
        before = _identity(os.fstat(stream.fileno()))
        raw = stream.read()
        require(_identity(os.fstat(stream.fileno())) == before and len(raw) == before["bytes"],
                "Input changed during read: " + str(path))
    _unchanged_path(path, before)
    return raw, before


def _hash_regular(path):
    with _open_regular(path) as stream:
        before = _identity(os.fstat(stream.fileno()))
        digest = hashlib.sha256()
        count = 0
        for chunk in iter(lambda: stream.read(CHUNK), b""):
            count += len(chunk)
            digest.update(chunk)
        require(_identity(os.fstat(stream.fileno())) == before and count == before["bytes"],
                "Archive changed during hashing")
    _unchanged_path(path, before)
    return digest.hexdigest(), before


def _sha(value, length):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None


def _positive_id(value):
    require(type(value) in (str, int) and re.fullmatch(r"[1-9][0-9]*", str(value)) is not None,
            "Expected a positive decimal identity")
    return int(value)


def _timestamp(value):
    require(isinstance(value, str) and value.endswith("Z"), "Expected a raw UTC provider timestamp")
    parsed = datetime.datetime.fromisoformat(value[:-1] + "+00:00")
    require(parsed.utcoffset() == datetime.timedelta(0), "Provider timestamp is not UTC")
    return parsed


def _repository(value, full=False):
    require(isinstance(value, dict) and value.get("id") == REPOSITORY_ID and
            value.get("name") == "unit-vector-flows-lean" and value.get("url") == API,
            "Provider repository identity differs")
    if full:
        require(value.get("full_name") == REPOSITORY, "Provider full repository identity differs")


def _safe_name(name):
    require(isinstance(name, str) and name and not name.startswith("/") and
            "\\" not in name and ":" not in name and
            not any(ord(c) < 32 or ord(c) == 127 for c in name), "Unsafe archive path")
    require(all(part not in ("", ".", "..") for part in name.split("/")) and
            str(PurePosixPath(name)) == name, "Noncanonical archive path: " + name)


def _validate_archive(path, archive_identity):
    with _open_regular(path) as stream:
        require(_identity(os.fstat(stream.fileno())) == archive_identity,
                "Archive changed before ZIP inspection")
        with zipfile.ZipFile(stream) as archive:
            records = archive.infolist()
            names = [entry.filename for entry in records]
            require(len(names) == len(set(names)) and len(records) > 1, "Duplicate or empty archive")
            require(len({entry.header_offset for entry in records}) == len(records),
                    "Overlapping archive member headers")
            for entry in records:
                _safe_name(entry.filename)
                require(not entry.is_dir() and not (entry.external_attr & 0x10),
                        "Directory entry is outside the exact file-only archive: " + entry.filename)
                kind = stat.S_IFMT(entry.external_attr >> 16)
                require(kind in (0, stat.S_IFREG), "Symlink or special archive member: " + entry.filename)
                require(not (entry.flag_bits & 1), "Encrypted archive member: " + entry.filename)
                require(entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                        "Unreviewed archive compression method")
            require(MANIFEST in names and CANDIDATE in names, "Incomplete candidate archive")
            manifest_raw = archive.read(MANIFEST)
            manifest = json_unique(manifest_raw)
            require(isinstance(manifest, dict) and
                    manifest.get("schema") == "native-local-fullness-evidence/v1" and
                    manifest.get("candidate_complete") is True, "Manifest is not a complete candidate")
            files = manifest.get("files")
            require(isinstance(files, dict) and set(files) == set(names) - {MANIFEST},
                    "Manifest does not describe the exact archive file set")
            by_name = {entry.filename: entry for entry in records}
            for name, record in files.items():
                _safe_name(name)
                require(isinstance(record, dict) and set(record) == {"bytes", "sha256"} and
                        type(record["bytes"]) is int and record["bytes"] >= 0 and
                        _sha(record["sha256"], 64), "Invalid manifest file record: " + name)
                require(by_name[name].file_size == record["bytes"], "Manifest file size differs: " + name)
                digest = hashlib.sha256()
                count = 0
                with archive.open(by_name[name]) as member:
                    for chunk in iter(lambda: member.read(CHUNK), b""):
                        count += len(chunk)
                        digest.update(chunk)
                require(count == record["bytes"] and digest.hexdigest() == record["sha256"],
                        "Manifest file content differs: " + name)
            candidate_raw = archive.read(CANDIDATE)
            candidate = json_unique(candidate_raw)
            require(isinstance(candidate, dict) and
                    candidate.get("schema") == "native-local-fullness-hosted-candidate/v1" and
                    candidate.get("status") == "strict-checks-complete-independent-review-required",
                    "Candidate has not completed strict checks")
        require(_identity(os.fstat(stream.fileno())) == archive_identity,
                "Archive changed during ZIP inspection")
    _unchanged_path(path, archive_identity)
    return manifest, candidate, sha256(manifest_raw), sha256(candidate_raw), len(files)


def authenticate(args):
    """Authenticate raw provider identities and every byte of the candidate ZIP.

    Return only identity/provenance metadata. The caller must additionally use
    ``assert_open_archive_identity`` after opening its ZIP and
    ``assert_archive_unchanged`` before publishing any successful result.
    """
    head_sha = args.expected_helper_commit
    require(args.pull_request == PULL_REQUEST and _sha(head_sha, 40),
            "Expected PR or immutable reviewed helper commit differs")
    run_id = _positive_id(args.expected_run_id)
    artifact_id = _positive_id(args.expected_artifact_id)
    inputs = {
        "runMetadata": Path(args.run_metadata),
        "artifactMetadata": Path(args.artifact_metadata),
        "workflowCommitMetadata": Path(args.workflow_commit_metadata),
    }
    raw, identities, decoded = {}, {}, {}
    for key, path in inputs.items():
        raw[key], identities[key] = _read_regular(path)
        decoded[key] = json_unique(raw[key])
        require(isinstance(decoded[key], dict), "Raw provider response must be an object: " + key)
    run, artifact, commit = (decoded[k] for k in ("runMetadata", "artifactMetadata", "workflowCommitMetadata"))
    require(type(run.get("id")) is int and run["id"] == run_id and
            run.get("status") == "completed" and run.get("conclusion") == "success" and
            type(run.get("run_attempt")) is int and run["run_attempt"] == 1 and
            run.get("event") == "pull_request" and run.get("path") == WORKFLOW_PATH and
            run.get("head_sha") == head_sha and run.get("head_branch") == HEAD_BRANCH and
            run.get("url") == API + "/actions/runs/" + str(run_id) and
            run.get("html_url") == WEB + "/actions/runs/" + str(run_id),
            "Raw run identity, successful completion, or workflow boundary differs")
    _repository(run.get("repository"), full=True)
    _repository(run.get("head_repository"), full=True)
    require(run.get("head_commit", {}).get("id") == head_sha,
            "Run head-commit object differs")
    pulls = run.get("pull_requests")
    require(isinstance(pulls, list) and len(pulls) == 1, "Run must identify exactly the reviewed PR")
    pull = pulls[0]
    require(pull.get("number") == PULL_REQUEST and pull.get("url") == API + "/pulls/31" and
            pull.get("head", {}).get("ref") == HEAD_BRANCH and pull.get("base", {}).get("ref") == BASE_BRANCH,
            "Run PR identity differs")
    _repository(pull["head"].get("repo"))
    _repository(pull["base"].get("repo"))
    # GitHub's nested PR object follows the current PR even in old run/attempt
    # responses. Preserve it as an observation; historical execution is bound
    # by the immutable run head, head_commit, artifact head and merge parents.
    observed_pr_head = pull["head"].get("sha")
    observed_pr_base = pull["base"].get("sha")
    require(_sha(observed_pr_head, 40) and _sha(observed_pr_base, 40),
            "Invalid observed PR head/base SHA")
    started, completed = _timestamp(run["run_started_at"]), _timestamp(run["updated_at"])
    require(started <= completed, "Provider run interval is reversed")
    require(type(artifact.get("id")) is int and artifact["id"] == artifact_id and
            artifact.get("name") == "native-local-fullness-evidence-" + str(run_id) + "-1" and
            artifact.get("expired") is False and
            artifact.get("url") == API + "/actions/artifacts/" + str(artifact_id) and
            artifact.get("archive_download_url") == API + "/actions/artifacts/" + str(artifact_id) + "/zip",
            "Artifact identity/name/availability differs")
    require(_timestamp(artifact["expires_at"]) > datetime.datetime.now(datetime.timezone.utc),
            "Artifact is expired at review time")
    owner = artifact.get("workflow_run", {})
    require(owner.get("id") == run_id and owner.get("repository_id") == REPOSITORY_ID and
            owner.get("head_repository_id") == REPOSITORY_ID and
            owner.get("head_sha") == head_sha and owner.get("head_branch") == HEAD_BRANCH,
            "Artifact does not belong to the exact run/head/repository")
    archive_sha, archive_identity = _hash_regular(args.artifact_zip)
    require(type(artifact.get("size_in_bytes")) is int and
            artifact["size_in_bytes"] == archive_identity["bytes"] and
            artifact.get("digest") == "sha256:" + archive_sha, "Provider artifact size or SHA256 differs")
    manifest, candidate, manifest_sha, candidate_sha, count = _validate_archive(args.artifact_zip, archive_identity)
    require(str(manifest.get("run_id")) == str(run_id) and str(manifest.get("run_attempt")) == "1" and
            str(candidate.get("run_id")) == str(run_id) and str(candidate.get("run_attempt")) == "1",
            "Archive run/attempt differs from provider")
    runtime = candidate.get("workflow_commit")
    require(_sha(runtime, 40) and candidate.get("workflow_sha") == runtime,
            "Candidate runtime workflow commit differs")
    require(commit.get("sha") == runtime and
            commit.get("url") in {API + "/commits/" + runtime, API + "/git/commits/" + runtime},
            "Raw runtime merge-commit identity differs")
    parents = commit.get("parents")
    require(isinstance(parents, list) and len(parents) == 2 and
            [parent.get("sha") for parent in parents] == [WORKFLOW_BASE_COMMIT, head_sha],
            "Runtime merge does not have the pinned original base and reviewed CI head as parents")
    for parent in parents:
        require(parent.get("url") in {API + "/commits/" + parent["sha"], API + "/git/commits/" + parent["sha"]},
                "Runtime merge parent repository differs")
    begin, finish = candidate.get("started_unix"), candidate.get("finished_unix")
    require(all(type(t) in (int, float) and math.isfinite(t) for t in (begin, finish)) and
            started.timestamp() <= begin <= finish <= completed.timestamp() + 1,
            "Candidate interval is not inside the provider run")
    for key, path in inputs.items():
        _unchanged_path(path, identities[key])
    return {
        "runId": run_id,
        "runAttempt": 1,
        "artifactId": artifact_id,
        "artifactSha256": archive_sha,
        "artifactBytes": archive_identity["bytes"],
        "artifactIdentity": archive_identity,
        "workflowHeadSha": head_sha,
        "workflowBaseSha": WORKFLOW_BASE_COMMIT,
        "workflowMergeSha": runtime,
        "workflowPath": WORKFLOW_PATH,
        "repository": REPOSITORY,
        "repositoryId": REPOSITORY_ID,
        "pullRequest": PULL_REQUEST,
        "providerRunUrl": run["html_url"],
        "providerArtifactUrl": artifact["url"],
        "providerPullRequestObservation": {
            "number": PULL_REQUEST,
            "headRef": HEAD_BRANCH,
            "headSha": observed_pr_head,
            "baseRef": BASE_BRANCH,
            "baseSha": observed_pr_base,
            "usedAsHistoricalCommitBinding": False,
            "reason": "Nested PR metadata is mutable; historical identity uses the exact run head, head_commit, artifact head, authenticated helper commit, and both pinned runtime merge parents.",
        },
        "providerInputSha256": {key: sha256(value) for key, value in raw.items()},
        "providerInputIdentity": identities,
        "providerInputPaths": {key: str(path.absolute()) for key, path in inputs.items()},
        "providerAuthenticatedManifestSha256": manifest_sha,
        "providerAuthenticatedCandidateSha256": candidate_sha,
        "archiveFilesVerified": count,
    }


def assert_open_archive_identity(archive, provider):
    """Bind the core's open archive descriptor to the already hashed file."""
    require(archive.fp is not None and _identity(os.fstat(archive.fp.fileno())) == provider["artifactIdentity"],
            "Core opened a different archive after authentication")


def assert_archive_unchanged(args, provider):
    """Final compare-and-swap read guard before the core writes any result."""
    current_sha, current_identity = _hash_regular(args.artifact_zip)
    require(current_identity == provider["artifactIdentity"] and current_sha == provider["artifactSha256"],
            "Authenticated archive changed during independent review")
    for key, path in provider["providerInputPaths"].items():
        raw, identity = _read_regular(path)
        require(identity == provider["providerInputIdentity"][key] and
                sha256(raw) == provider["providerInputSha256"][key],
                "Raw provider input changed during independent review: " + key)
