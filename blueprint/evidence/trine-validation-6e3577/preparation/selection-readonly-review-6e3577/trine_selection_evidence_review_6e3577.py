#!/usr/bin/env python3
"""Read-only transport for the unchanged original compactness-selection checker.

The original common checker/profile is unchanged. Only the exact selected job
can establish success; the actual overall matrix conclusion is preserved.
The context pin is deliberately UNFILLED until independent completed-run review.
"""
from __future__ import annotations

import base64
from datetime import datetime, timezone
import hashlib
import importlib.util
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
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY + "/"
BRANCH = "codex/trine-selection-evidence-review-20261208-6e3577"
WORKFLOW = ".github/workflows/trine-selection-evidence-review-6e3577.yml"
SOURCE = "49007d9d917813ecb02bab076f95806765472c1f"
PROFILE = "compactness-selection"
PROOF_RUN = 47903016041
PROOF_ATTEMPT = 2
PROOF_JOB = 147269459287
PROOF_HEAD = "bc908077c4f74ab2dca565c5132f11ad77503426"
PROOF_BRANCH = "codex/validate-trine-proof-pins-20261207-6e3577"
PROOF_WORKFLOW = ".github/workflows/trine-pins-6e3577.yml"
PROOF_WORKFLOW_BLOB = "ff58ed1812b51fb4de3bdf50710b8121cc1a63fc"
PROOF_WORKFLOW_SHA256 = "b299372b18c7348c60474a12a32e768a44e9e2e5d4f67001021fba3de9ec37b9"
EVIDENCE_NAME = "trine-6e3577-evidence-" + SOURCE + "-2"
# This fixed additive list is filled from independent proof490 source review.
# It does not alter the frozen map or claim recursive completeness.
SUPPLEMENTAL_MANIFEST_PIN = {
    "git_blob": "4d7fc2eb13178f0283aa1ea0e5af9ba866534338",
    "sha256": "c2030cf701debc1db43cbc62e2f3ed4a4ddbd883baaa1236b8a27072b3da3a29",
    "bytes": 33878,
}
SUPPLEMENTAL_SOURCE_PINS = {
    "JainFirst/Floer/Disc.lean": {
        "git_blob": "c8a679248bca889695154ad2851c839c56ef8e69",
        "sha256": "4528621f982e42cbea778ba162a5b5f007b7f8ac7cf4fc0c33b13b1ddab0adbb",
        "bytes": 10886
    },
    "JainFirst/Floer/HamiltonianStationaryStrip.lean": {
        "git_blob": "59d6c8537ac670e5dc65c945b3ca07a9fd64eb7b",
        "sha256": "7528f4959cef3ab0606c515815efc9f41b5704aa9dd7b7ce18d99c59e2bbd379",
        "bytes": 327
    },
    "JainFirst/Floer/SplitProductClasses.lean": {
        "git_blob": "58a800d482e3b1cd6175a9badd54ae54ee67214a",
        "sha256": "e6467afea3cd8fc85a881b732098bb83987f1f1fa521240d3efa361f6d0ff62b",
        "bytes": 4386
    },
    "JainFirst/Floer/SplitProductIsolatedFactors.lean": {
        "git_blob": "920b8fe38e1c37aa1b5e38c5aef319a3a5e2c0cc",
        "sha256": "3e6b308156c603751f575e941962356cdbe52bf8acf331cb3c500ada981bc95d",
        "bytes": 4892
    },
    "JainFirst/Floer/SplitProductRelativeTranslation.lean": {
        "git_blob": "174ace48b02fd7693bf90858166db49004424d88",
        "sha256": "d60a2d7f5c277e89d3480a805315303b2dc0666f8f6cece97a56f1a5d4b005da",
        "bytes": 7123
    },
    "JainFirst/Floer/SplitProductTranslation.lean": {
        "git_blob": "bcf5fd9e12538f1a9900ee9deede4505c8af17de",
        "sha256": "78998182cbbd75bb78ab7d56a8e41368ace2d495ab9343f70f64d4a0eb8dbdd6",
        "bytes": 5541
    },
    "JainFirst/Floer/Strip.lean": {
        "git_blob": "87371319f0c4c9bbfe99e880f4de750059f379b8",
        "sha256": "988d57cd7de50f96b61feb1bba1925bf4d00d674edac04c7a3eb612daf85ca1d",
        "bytes": 489
    },
    "JainFirst/Floer/StripTopologyCore.lean": {
        "git_blob": "d26a4d0d7e6e1fd72c802e232ac7a66c596c8342",
        "sha256": "29699522fdd20dc2f81c18773378a64f105c20d1a413868cb999fe3e08fcd9c3",
        "bytes": 1358
    },
    "JainFirst/Floer/V4/PairExistence/StripChordDecay.lean": {
        "git_blob": "fa0d0abeaa602e42c7c1654eed148df110e1605e",
        "sha256": "f79e6f0feeadc6f9cb5e38d46803b578ed132fe5e58cd37bc81285b7c0ff0c32",
        "bytes": 4553
    },
    "JainFirst/Pairwise/NativeBaseStageQuotientEndCap.lean": {
        "git_blob": "c91864087ab342baf2ba701d00eb77ec8ccbfc6d",
        "sha256": "d3c077b0f1a5b2ae8a9bbec2f2238999e6a084bbef29ce9e9767f68db7442ef0",
        "bytes": 2718
    },
    "JainFirst/Pairwise/NativeBaseStageQuotientEndJets.lean": {
        "git_blob": "87dd67a37b7af4c9b4b76e27a7db2bbffb52a3aa",
        "sha256": "2175102607b58b00bf777b80bcdb06d1eb8485a518498981eed193b3e5323030",
        "bytes": 5211
    },
    "JainFirst/Pairwise/TrineHeightChainIndex.lean": {
        "git_blob": "c43c74e04a05af81a7e76d1f56d566d9159ad705",
        "sha256": "605114d9479da760373ad989ab1ce20c56774a5ee07c902e7e22a4fa9b77d083",
        "bytes": 4546
    },
    "JainFirst/Pairwise/TrineHeightClosedChainIndex.lean": {
        "git_blob": "e61b4149ed2cf7caebd1ba8174788b4d4d06a796",
        "sha256": "0655dc5181bebc7e7fc6356b500805603e0c8bb238c9bc6219b266e3b46a37dd",
        "bytes": 4429
    },
    "JainFirst/Pairwise/TrineHeightDiagonalIndexEnergy.lean": {
        "git_blob": "419fb20c3f32bdd3681e32811643c4f99b9ca1f7",
        "sha256": "51a16334fb7f2e9ce43884ffb66ff86a53981f29ea11462a508c3477d6f714d6",
        "bytes": 6614
    },
    "JainFirst/Pairwise/TrineHeightIndexTwoProfiles.lean": {
        "git_blob": "330bbd47c3af00b44bc51d147d0fade8f1004f65",
        "sha256": "f3bfc7add847808c4314c9b8e166cda6867a91da87fac96495fbb36721155f68",
        "bytes": 10265
    },
    "JainFirst/Pairwise/TrineHeightLowEnergyProfiles.lean": {
        "git_blob": "1de63d97fd0ed9742e0e933c93ced62e05d5411e",
        "sha256": "8642c98871efc141626cedd50bc371ba05053cf8952769729e684bf3b2bb42fe",
        "bytes": 3540
    },
    "JainFirst/Pairwise/TrineHeightRegularIndexPositive.lean": {
        "git_blob": "804b47c32b8d294a8e87f0636919ed73704bbcf8",
        "sha256": "2852559e22ab931830ffd4b0df1087e29631b33656c3cc32bd934e47cf7b0264",
        "bytes": 7248
    },
    "JainFirst/Pairwise/TrineHeightSelectedIndexPhase.lean": {
        "git_blob": "48924d321b60758e275f081da8fc1d67460dac01",
        "sha256": "e4b1afecb7aa9d7048953eca7640279f19f78562b9c9a93b1d4165f040d04194",
        "bytes": 6163
    },
    "JainFirst/Pairwise/TrineHeightSelectedProfileIndices.lean": {
        "git_blob": "4be0ce0c1836c7a987d1a15d530b831f0a51ac9c",
        "sha256": "a801c311f55c2252d0ec1ea8d8c8d70621c0c2bc550bfaac31377c65a4ef6613",
        "bytes": 7654
    },
    "JainFirst/Pairwise/TrineHeightSignedIndexAdditivity.lean": {
        "git_blob": "0ed2d669039841484ac270cca72ab078d05758d8",
        "sha256": "e51e28087a3e49f9ecea3e34fcd9a225df3a7168ef3c56ba4075a51f41a3e47f",
        "bytes": 7693
    },
    "JainFirst/Pairwise/TrineSpatialClosedChainThomGeometry.lean": {
        "git_blob": "d0c2f834b9e19e02012c3e2f504e234a8cca857f",
        "sha256": "02ca8ece8121c04ce3322868ee76188ed06462a1e4e52f93be628fbc1e6eeb28",
        "bytes": 10017
    },
    "JainFirst/Pairwise/TrineSpatialGeometricChainWinding.lean": {
        "git_blob": "64c9a2a0fed05ff3a7e05c3488971836970ea69e",
        "sha256": "f762ec28fcc5c4cf8b323cfd2fa42f18305a0b7c7cb5e8ef36cf2c52fa21742d",
        "bytes": 6707
    },
    "JainFirst/Pairwise/TrineSpatialGeometricIndexCoherence.lean": {
        "git_blob": "9e3aa9118e5e9660672492baa17a0f91cc5164d7",
        "sha256": "22e756cd1e15ade2ff711a786de5ba11bcea4cde1c0a36a224d075591e39f0f6",
        "bytes": 5687
    }
}
SUPPLEMENTAL_BOUNDARY = {
    "checked_additional_paths": 23, "unexpanded_absent_frontier_paths": 28,
    "complete_recursive_closure": False, "frontier_exhausts_all_omissions": False,
    "scope": "Exact source identities along the bounded reviewed import traversal only",
}
CONTEXT_PIN = {
    "git_blob": "UNFILLED_CONTEXT_GIT_BLOB",
    "sha256": "UNFILLED_CONTEXT_SHA256",
    "bytes": 0,
}
FILES = {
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
    "original-proof-workflow.yml": {
        "git_blob": PROOF_WORKFLOW_BLOB, "sha256": PROOF_WORKFLOW_SHA256, "bytes": 7263,
    },
}
EVIDENCE_LIMIT = 512 * 1024**2
LOG_LIMIT = 128 * 1024**2
CONTEXT_LIMIT = 256 * 1024
REPORT_LIMIT = 256 * 1024
PART_BYTES = 16 * 1024
CONTROL_STEP = "Record actual executed workflow and immutable proof source"
UPLOAD_STEP = "Upload source-pinned proof evidence"
REQUIRED_STEPS = (
    CONTROL_STEP,
    "Test build controls and private namespace isolation",
    "Reserve space on this disposable hosted runner",
    "Install pinned compiler",
    "Compute common ABI key",
    "Restore compatible incremental progress",
    "Restore exact dependency sources and official mathlib cache",
    "Plan exactly one reviewed contribution",
    "Incremental dependency build with common tooling",
    "Fresh owned roots, exhaustive audit, and independent contract check",
    "Export owned evidence and complete identity inventories",
    UPLOAD_STEP,
)
# The conditional explicit checkpoint-fetch step can legitimately be skipped.
# Cache save success is not proof evidence and is not inferred here.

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


def compare_artifact(actual, expected):
    equal_fields(actual, expected, ["id", "name", "size_in_bytes", "digest", "expired"], "artifact")
    equal_fields(actual["workflow_run"], expected["workflow_run"], ["id", "head_sha"], "artifact.workflow_run")
    need(actual["expired"] is False, "Required artifact has expired")



def compare_selection_run(actual, expected):
    equal_fields(actual, expected, ["id", "run_attempt", "head_sha", "head_branch",
                                   "path", "event", "status", "conclusion"], "selection run")
    need(actual["id"] == PROOF_RUN and actual["run_attempt"] == PROOF_ATTEMPT
         and actual["head_sha"] == PROOF_HEAD and actual["head_branch"] == PROOF_BRANCH
         and actual["path"] == PROOF_WORKFLOW and actual["event"] == "pull_request"
         and actual["status"] == "completed", "Wrong or incomplete exact selection run")
    # Preserve a non-success overall matrix conclusion; only this job is selected.
    need(isinstance(actual["conclusion"], str) and bool(actual["conclusion"]),
         "Actual completed matrix conclusion is unavailable")
    for name in ("repository", "head_repository"):
        need(actual[name]["full_name"] == expected[name]["full_name"] == REPOSITORY,
             "Selection run repository differs")


def compare_selection_job(actual, expected):
    equal_fields(actual, expected, ["id", "run_id", "run_attempt", "head_sha",
                                   "name", "status", "conclusion"], "selection job")
    need(actual["id"] == PROOF_JOB and actual["run_id"] == PROOF_RUN
         and actual["run_attempt"] == PROOF_ATTEMPT and actual["head_sha"] == PROOF_HEAD
         and actual["name"] == PROFILE and actual["status"] == "completed"
         and actual["conclusion"] == "success", "Exact selection job has not succeeded")
    numbers = []
    for name in REQUIRED_STEPS:
        left = [x for x in actual["steps"] if x["name"] == name]
        right = [x for x in expected["steps"] if x["name"] == name]
        need(len(left) == len(right) == 1, "Required selection step missing or duplicated")
        fields = ["name", "number", "status", "conclusion"]
        if name in (CONTROL_STEP, UPLOAD_STEP):
            fields += ["started_at", "completed_at"]
        equal_fields(left[0], right[0], fields, "selection step")
        need(left[0]["status"] == "completed" and left[0]["conclusion"] == "success",
             "Required selected-job step did not succeed")
        numbers.append(positive(left[0]["number"], "step number"))
    need(numbers == sorted(set(numbers)), "Required selection steps are not uniquely ordered")


def selection_projection(context):
    """The flat checker context is derived only from independently pinned provenance."""
    need(context["schema"] == "trine-selection-readonly-external-context/v1"
         and context["repository"] == REPOSITORY and context["source_commit"] == SOURCE,
         "Wrong independent selection context")
    need(context["authentication"]["source"] == "independent-github-api-and-completed-job-log"
         and context["authentication"]["archive_fields_used_as_authority"] is False,
         "Selection context authority must be independent of the ZIP")
    run, job, artifact, execution = (
        context["run"], context["job"], context["artifact"], context["execution"])
    compare_selection_run(run, run)
    compare_selection_job(job, job)
    need(context["job_log"]["job_id"] == PROOF_JOB
         and context["job_log"]["run_id"] == PROOF_RUN
         and context["job_log"]["run_attempt"] == PROOF_ATTEMPT,
         "Log provenance belongs to another job or attempt")
    need(artifact["name"] == EVIDENCE_NAME and artifact["expired"] is False
         and artifact["workflow_run"]["id"] == PROOF_RUN
         and artifact["workflow_run"]["head_sha"] == PROOF_HEAD,
         "Artifact is not the new source-490 attempt-two evidence")
    positive(artifact["id"], "selection artifact")
    positive(artifact["size_in_bytes"], "selection artifact size")
    need(artifact["size_in_bytes"] <= EVIDENCE_LIMIT
         and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
         "Selection evidence size/digest is invalid")
    expected_keys = {
        "repository", "control_path", "control_commit", "control_blob_sha",
        "control_sha256", "source_commit", "requested_source_commit",
        "event_commit", "workflow_ref", "run_id", "run_attempt", "acceptance",
    }
    need(isinstance(execution, dict) and execution.keys() == expected_keys,
         "Original executed-control context schema differs")
    need(execution["repository"] == REPOSITORY and execution["control_path"] == PROOF_WORKFLOW
         and execution["source_commit"] == execution["requested_source_commit"] == SOURCE
         and execution["control_blob_sha"] == PROOF_WORKFLOW_BLOB
         and execution["control_sha256"] == PROOF_WORKFLOW_SHA256
         and execution["run_id"] == str(PROOF_RUN)
         and execution["run_attempt"] == str(PROOF_ATTEMPT)
         and execution["acceptance"] == "identity-only-no-proof-acceptance",
         "Original source/workflow/run identity differs")
    need(re.fullmatch(r"[0-9a-f]{40}", execution["control_commit"])
         and re.fullmatch(r"[0-9a-f]{40}", execution["event_commit"])
         and re.fullmatch(re.escape(REPOSITORY + "/" + PROOF_WORKFLOW)
                          + r"@refs/pull/[1-9][0-9]*/merge", execution["workflow_ref"]),
         "Invalid actual original control/event/workflow ref")
    expected = {
        "repository": REPOSITORY, "source_commit": SOURCE,
        "run_id": PROOF_RUN, "run_attempt": PROOF_ATTEMPT, "job_id": PROOF_JOB,
        "run_status": run["status"], "run_conclusion": run["conclusion"],
        "job_conclusion": job["conclusion"], "artifact_sha256": artifact["digest"],
        "control_commit": execution["control_commit"],
        "control_blob_sha": execution["control_blob_sha"],
        "event_commit": execution["event_commit"], "workflow_ref": execution["workflow_ref"],
    }
    need(context["flat_context"] == expected,
         "Flat checker context differs from independently pinned API/control provenance")
    return expected


def authenticate_selection_context(context):
    flat = selection_projection(context)
    compare_selection_run(
        api_json(f"actions/runs/{PROOF_RUN}/attempts/{PROOF_ATTEMPT}"), context["run"])
    compare_selection_job(api_json(f"actions/jobs/{PROOF_JOB}"), context["job"])
    artifact = context["artifact"]
    compare_artifact(api_json(f"actions/artifacts/{artifact['id']}"), artifact)
    return flat


def verify_original_workflow_snapshot(context, downloaded_blob):
    """Authenticate immutable control membership from the independently pinned API read."""
    read = context["workflow_contents"]
    need(read["requested_ref"] == context["execution"]["control_commit"]
         and read["requested_path"] == PROOF_WORKFLOW
         and read["api_url"] == API + "contents/" + PROOF_WORKFLOW
             + "?ref=" + context["execution"]["control_commit"],
         "Original workflow contents provenance has the wrong control/path")
    response = read["response"]
    need(response["path"] == PROOF_WORKFLOW and response["type"] == "file"
         and response["sha"] == PROOF_WORKFLOW_BLOB and response["encoding"] == "base64"
         and response["size"] == 7263, "Original workflow API response differs")
    data = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    need(len(data) == 7263 and sha(data) == PROOF_WORKFLOW_SHA256
         and blob_sha(data) == PROOF_WORKFLOW_BLOB and data == downloaded_blob,
         "Original executed workflow bytes differ from ff58/b299")
    return {"control_commit": read["requested_ref"], "git_blob": PROOF_WORKFLOW_BLOB,
            "sha256": PROOF_WORKFLOW_SHA256,
            "authority": "independently pinned contents-at-control API response plus fresh immutable Git blob read"}


def utc_seconds(value):
    need(isinstance(value, str) and value.endswith("Z"), "Missing completed UTC step time")
    return datetime.fromisoformat(value[:-1] + "+00:00").timestamp()


def step_output(log, job, step_name, command_marker):
    """Actual output in a unique command group and independently authenticated step window."""
    found = [x for x in job["steps"] if x["name"] == step_name]
    need(len(found) == 1, "Selected output step is not unique")
    lower, upper = utc_seconds(found[0]["started_at"]), utc_seconds(found[0]["completed_at"]) + 1
    need(lower < upper, "Invalid selected step window")
    rows = []
    for line in log.decode("utf-8", errors="strict").splitlines():
        match = re.fullmatch(r"(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z) (.*)", line)
        if match:
            rows.append((utc_seconds(match.group(1)), match.group(2)))
    starts = [i for i, (when, payload) in enumerate(rows)
              if payload == command_marker and lower <= when < upper]
    need(len(starts) == 1, "Selected command group is missing or ambiguous")
    end, depth = starts[0] + 1, 1
    while end < len(rows) and depth:
        payload = rows[end][1]
        if payload.startswith("##[group]"):
            depth += 1
        elif payload.startswith("##[endgroup]"):
            depth -= 1
        end += 1
    need(depth == 0, "Selected command echo is not closed")
    output = []
    for when, payload in rows[end:]:
        if payload.startswith("##[group]"):
            break
        if lower <= when < upper and "\x1b" not in payload and not payload.startswith("##["):
            output.append(payload)
    return output


def verify_selection_log(log, context):
    descriptor = context["job_log"]
    need(len(log) == descriptor["bytes"] and sha(log) == descriptor["sha256"],
         "Complete selected-job log differs from independent provenance")
    control_lines = step_output(
        log, context["job"], CONTROL_STEP, "##[group]Run mkdir -p .lean-ci/evidence-6e3577")
    identities = []
    for line in control_lines:
        if not line.startswith("{"):
            continue
        try:
            value = js(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and value.get("control_path") == PROOF_WORKFLOW:
            identities.append(value)
    need(len(identities) == 1 and identities[0] == context["execution"],
         "Actual selected-job control output differs from the independent context")
    lines = step_output(log, context["job"], UPLOAD_STEP, "##[group]Run actions/upload-artifact@v4")
    artifact = context["artifact"]
    digests = [m.group(1) for line in lines
               if (m := re.fullmatch(r"SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})", line))]
    pattern = re.escape("Artifact " + EVIDENCE_NAME) + r" has been successfully uploaded! Final size is ([0-9]+) bytes\. Artifact ID is ([0-9]+)"
    uploads = [(int(m.group(1)), int(m.group(2))) for line in lines
               if (m := re.fullmatch(pattern, line))]
    expected_url = (f"Artifact download URL: https://github.com/{REPOSITORY}/actions/runs/"
                    f"{PROOF_RUN}/artifacts/{artifact['id']}")
    need(digests == [artifact["digest"].removeprefix("sha256:")]
         and uploads == [(artifact["size_in_bytes"], artifact["id"])]
         and lines.count(expected_url) == 1,
         "Actual selected-job upload record differs from the suffix-two artifact")
    return {"job_id": PROOF_JOB, "bytes": len(log), "sha256": sha(log),
            "actual_control_identity": identities[0], "actual_upload_artifact": artifact["id"],
            "historical_equation_job_used": False}


def checker_command(work, archive, flat_path, report_path):
    return [sys.executable, str(work / "review_trine_evidence.py"), str(archive),
            "--profile", PROFILE, "--context", str(flat_path),
            "--upstream-sources", str(work / "compiler-source-map.json"),
            "--output", str(report_path)]


def verify_selection_report(report, flat):
    need(report["status"] == "evidence-integrity-and-executed-audit-pass"
         and report["profile"] == PROFILE and report["source_commit"] == SOURCE
         and report["run_id"] == PROOF_RUN and report["run_attempt"] == PROOF_ATTEMPT
         and report["run_conclusion"] == flat["run_conclusion"]
         and report["job_conclusion"] == "success"
         and report["artifact_sha256"] == flat["artifact_sha256"]
         and report["control_commit"] == flat["control_commit"]
         and report["control_sha256"] == PROOF_WORKFLOW_SHA256,
         "Unchanged selection checker output identity/conclusion differs")


def supplemental_source_census(common_path, archive, context, report_bytes):
    """Use the exact frozen Evidence reader on the same authenticated ZIP."""
    flat = selection_projection(context)
    verify_selection_report(js(report_bytes), flat)
    need(len(SUPPLEMENTAL_SOURCE_PINS) == SUPPLEMENTAL_BOUNDARY["checked_additional_paths"] == 23,
         "Independent supplemental source pin census differs")
    pin = FILES["review_trine_evidence.py"]
    need(common_path.is_file() and not common_path.is_symlink(),
         "Frozen common reader is not a regular file")
    common_bytes = common_path.read_bytes()
    need(len(common_bytes) == pin["bytes"] and sha(common_bytes) == pin["sha256"]
         and blob_sha(common_bytes) == pin["git_blob"], "Frozen common reader bytes differ")
    artifact = context["artifact"]
    need(archive.is_file() and not archive.is_symlink()
         and archive.stat().st_size == artifact["size_in_bytes"] <= EVIDENCE_LIMIT,
         "Supplemental census ZIP size or file type differs")
    spec = importlib.util.spec_from_file_location("frozen_selection_evidence_reader", common_path)
    need(spec is not None and spec.loader is not None, "Cannot load pinned Evidence reader")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Retain the object even if the unchanged initializer refuses the ZIP, so
    # its archive handle is closed on both positive and negative paths.
    evidence = module.Evidence.__new__(module.Evidence)
    try:
        module.Evidence.__init__(evidence, archive, artifact["digest"][7:])
        sources = evidence.shards("source-inputs", SOURCE)
        for path, source_pin in SUPPLEMENTAL_SOURCE_PINS.items():
            pinned(source_pin, 512 * 1024, "supplemental source")
            need(sources.get(path) == source_pin["sha256"],
                 "Missing or conflicting supplemental source-input: " + path)
        count = len(sources)
    finally:
        if hasattr(evidence, "zip"):
            evidence.zip.close()
    return {
        "schema": "trine-selection-supplemental-source-census/v1",
        "state": "INDEPENDENT_ADDITIONAL_SOURCE_PINS_MATCH_SAME_ARCHIVE",
        "repository": REPOSITORY, "source_commit": SOURCE,
        "run_id": PROOF_RUN, "run_attempt": PROOF_ATTEMPT, "job_id": PROOF_JOB,
        "artifact_id": artifact["id"], "archive_sha256": artifact["digest"],
        "archive_bytes": artifact["size_in_bytes"], "frozen_common_reader": pin,
        "unchanged_checker_report": {"bytes": len(report_bytes), "sha256": sha(report_bytes)},
        "source_input_count": count, "independent_supplemental_pins": SUPPLEMENTAL_SOURCE_PINS,
        "checked_relation": "source-inputs[path] equals each independently pinned source SHA256",
        "source_blob_and_byte_pins_are_independent_review_provenance": True,
        "independent_supplemental_manifest": SUPPLEMENTAL_MANIFEST_PIN,
        "bounded_review_scope": SUPPLEMENTAL_BOUNDARY,
        "frozen_2225_source_map_modified": False, "original_checker_report_modified": False,
        "recursive_completeness_claimed": False, "new_mathematical_acceptance": False,
    }


def supplemental_command(work, archive, context_path, report_path, output_path):
    return [sys.executable, str(Path(__file__).resolve()), "--supplemental-source-census",
            str(work / "review_trine_evidence.py"), str(archive), str(context_path),
            str(report_path), str(output_path)]


def supplemental_entry_point(arguments):
    need(len(arguments) == 5, "Wrong supplemental census arguments")
    for name in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
                 "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL"):
        need(not os.environ.get(name), "Supplemental census child retained credentials")
    common, archive, context_path, report_path, output_path = map(Path, arguments)
    need(context_path.is_file() and not context_path.is_symlink()
         and 0 < context_path.stat().st_size <= CONTEXT_LIMIT, "Supplemental context exceeds bound")
    need(report_path.is_file() and not report_path.is_symlink()
         and 0 < report_path.stat().st_size <= REPORT_LIMIT, "Original report exceeds bound")
    receipt = supplemental_source_census(
        common, archive, js(context_path.read_bytes()), report_path.read_bytes())
    data = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
    need(0 < len(data) <= PART_BYTES, "Supplemental receipt exceeds one bounded inline part")
    with output_path.open("xb") as stream:
        stream.write(data)


def verify_supplemental_receipt(receipt, context, report_bytes):
    artifact = context["artifact"]
    required = {
        "schema": "trine-selection-supplemental-source-census/v1",
        "state": "INDEPENDENT_ADDITIONAL_SOURCE_PINS_MATCH_SAME_ARCHIVE",
        "repository": REPOSITORY, "source_commit": SOURCE,
        "run_id": PROOF_RUN, "run_attempt": PROOF_ATTEMPT, "job_id": PROOF_JOB,
        "artifact_id": artifact["id"], "archive_sha256": artifact["digest"],
        "archive_bytes": artifact["size_in_bytes"],
        "frozen_common_reader": FILES["review_trine_evidence.py"],
        "unchanged_checker_report": {"bytes": len(report_bytes), "sha256": sha(report_bytes)},
        "independent_supplemental_pins": SUPPLEMENTAL_SOURCE_PINS,
        "checked_relation": "source-inputs[path] equals each independently pinned source SHA256",
        "source_blob_and_byte_pins_are_independent_review_provenance": True,
        "independent_supplemental_manifest": SUPPLEMENTAL_MANIFEST_PIN,
        "bounded_review_scope": SUPPLEMENTAL_BOUNDARY,
        "frozen_2225_source_map_modified": False, "original_checker_report_modified": False,
        "recursive_completeness_claimed": False, "new_mathematical_acceptance": False,
    }
    need(isinstance(receipt, dict) and receipt.keys() == required.keys() | {"source_input_count"},
         "Supplemental receipt schema differs")
    equal_fields(receipt, required, required, "supplemental receipt")
    need(type(receipt["source_input_count"]) is int
         and receipt["source_input_count"] >= len(SUPPLEMENTAL_SOURCE_PINS),
         "Supplemental source census is incomplete")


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
    manifest = {"schema": "trine-selection-review-inline/v1",
                "name": "selection-evidence-review.json", "bytes": len(data),
                "sha256": sha(data), "chunks": len(chunks), "chunk_bytes": PART_BYTES,
                "reconstruction": "strict base64 decode each ordered part; concatenate bytes without separator"}
    print("TRINE_SELECTION_REVIEW_MANIFEST " + json.dumps(manifest, sort_keys=True))
    for index, chunk in enumerate(chunks):
        value = {"index": index, "bytes": len(chunk), "sha256": sha(chunk),
                 "base64": base64.b64encode(chunk).decode("ascii")}
        print("TRINE_SELECTION_REVIEW_PART " + json.dumps(value, sort_keys=True))
    print("TRINE_SELECTION_REVIEW_END " + json.dumps(
        {"sha256": sha(data), "bytes": len(data), "chunks": len(chunks)}, sort_keys=True))
    return manifest



def main():
    pinned(CONTEXT_PIN, CONTEXT_LIMIT, "completed-selection external context")
    for value in FILES.values():
        pinned(value, 512 * 1024, "unchanged selection input")
    execution = launch_identity()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    need(runner_temp.is_dir(), "Hosted runner temporary directory is unavailable")
    output = runner_temp / "trine-selection-evidence-review-output-6e3577"
    need(not output.exists(), "Refusing to overwrite an existing selection output directory")
    with tempfile.TemporaryDirectory(prefix="trine-selection-review-") as directory:
        work = Path(directory)
        context_path = work / "independent-selection-context.json"
        context_bytes = fetch_blob(CONTEXT_PIN, context_path, CONTEXT_LIMIT)
        context = js(context_bytes)
        flat = authenticate_selection_context(context)
        source_bytes = {}
        for name, value in FILES.items():
            source_bytes[name] = fetch_blob(value, work / name, 512 * 1024)
        workflow_receipt = verify_original_workflow_snapshot(
            context, source_bytes["original-proof-workflow.yml"])
        log_path = work / "complete-selection-job.log"
        descriptor = context["job_log"]
        log_receipt = download(f"actions/jobs/{PROOF_JOB}/logs", log_path,
                               descriptor["bytes"], descriptor["sha256"], LOG_LIMIT, 300)
        log_identity = verify_selection_log(log_path.read_bytes(), context)
        # The flat projection is verified against independent context/logs before
        # opening the proof ZIP. No archive field supplies external authority.
        flat_path = work / "selection-flat-context.json"
        flat_bytes = (json.dumps(flat, indent=2, sort_keys=True) + "\n").encode()
        flat_path.write_bytes(flat_bytes)
        artifact = context["artifact"]
        archive = work / "selection-evidence.zip"
        artifact_receipt = download(f"actions/artifacts/{artifact['id']}/zip", archive,
                                    artifact["size_in_bytes"], artifact["digest"][7:],
                                    EVIDENCE_LIMIT, 900)
        report_path = work / "selection-evidence-review.json"
        environment = os.environ.copy()
        for name in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
                     "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL"):
            environment.pop(name, None)
        subprocess.run(checker_command(work, archive, flat_path, report_path),
                       cwd=work, env=environment, check=True, timeout=300)
        need(report_path.is_file() and not report_path.is_symlink()
             and 0 < report_path.stat().st_size <= REPORT_LIMIT,
             "Original checker did not produce a complete bounded report")
        report_bytes = report_path.read_bytes()
        verify_selection_report(js(report_bytes), flat)
        supplemental_path = work / "selection-supplemental-source-census.json"
        subprocess.run(supplemental_command(work, archive, context_path, report_path, supplemental_path),
                       cwd=work, env=environment, check=True, timeout=300)
        need(supplemental_path.is_file() and not supplemental_path.is_symlink()
             and 0 < supplemental_path.stat().st_size <= PART_BYTES,
             "Supplemental census did not produce its complete bounded receipt")
        supplemental_bytes = supplemental_path.read_bytes()
        verify_supplemental_receipt(js(supplemental_bytes), context, report_bytes)
        need(report_path.read_bytes() == report_bytes,
             "Supplemental census changed the unchanged original checker report")
        output.mkdir()
        (output / "selection-evidence-review.json").write_bytes(report_bytes)
        (output / "independent-selection-context.json").write_bytes(context_bytes)
        (output / "selection-flat-context.json").write_bytes(flat_bytes)
        (output / "selection-supplemental-source-census.json").write_bytes(supplemental_bytes)
        provenance = {
            "schema": "trine-selection-readonly-review-execution/v1",
            "state": "UNCHANGED_CHECKER_AND_SUPPLEMENTAL_CENSUS_PASSED_NOT_MATHEMATICAL_ACCEPTANCE",
            "observed_at_utc": datetime.now(timezone.utc).isoformat(), "execution": execution,
            "proof_run": PROOF_RUN, "proof_attempt": PROOF_ATTEMPT, "proof_job": PROOF_JOB,
            "proof_head": PROOF_HEAD, "proof_source": SOURCE,
            "overall_run_conclusion": flat["run_conclusion"], "selected_job_conclusion": "success",
            "context_pin": CONTEXT_PIN, "unchanged_input_pins": FILES,
            "flat_context": {"bytes": len(flat_bytes), "sha256": sha(flat_bytes)},
            "complete_job_log": log_receipt, "actual_log_identity": log_identity,
            "actual_original_workflow": workflow_receipt, "proof_evidence_zip": artifact_receipt,
            "report": {"bytes": len(report_bytes), "sha256": sha(report_bytes)},
            "supplemental_source_census": {"bytes": len(supplemental_bytes), "sha256": sha(supplemental_bytes)},
            "historical_equation_job_counted_as_fresh": False,
            "recovery_receipts_or_final_gate_required": False, "checkpoint_downloaded": False,
            "git_writes": False, "pr_writes": False, "blueprint_changes": False,
            "new_mathematical_acceptance": False, "signed_downloads_have_authorization": False,
        }
        (output / "launcher-provenance.json").write_text(json.dumps(provenance, indent=2, sort_keys=True) + "\n")
        inline = emit_report(report_bytes)
        (output / "inline-report-manifest.json").write_text(json.dumps(inline, indent=2, sort_keys=True) + "\n")
        print("TRINE_SELECTION_SUPPLEMENTAL_SOURCE_CENSUS " + json.dumps(
            {"bytes": len(supplemental_bytes), "sha256": sha(supplemental_bytes),
             "base64": base64.b64encode(supplemental_bytes).decode("ascii")}, sort_keys=True))
        print("TRINE_SELECTION_READONLY_REVIEW_EXECUTION " + json.dumps(provenance, sort_keys=True))


if __name__ == "__main__":
    try:
        if len(sys.argv) > 1:
            need(sys.argv[1] == "--supplemental-source-census", "Unknown launcher mode")
            supplemental_entry_point(sys.argv[2:])
        else:
            main()
    except (Refused, KeyError, TypeError, ValueError, OSError, zipfile.BadZipFile,
            subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        print("Read-only selection review refused: " + str(error), file=sys.stderr)
        sys.exit(1)
