#!/usr/bin/env python3
"""Draft: preserve the exact accepted provider ZIP as the existing v3 raw parts.

No new transport format, proof premise, source file, graph edit or acceptance is
introduced. The only remote mutation can be 635 new manifest-prescribed ZIP byte
parts on the exact owned PR branch. Missing actual report/manifest/parent pins
stop execution before network access. There is no local artifact download here.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "gexahedron/unit-vector-flows-lean"
CONTROLLER_BRANCH = "evidence/autonomous-weights-6c82-v3-raw-publisher"
TARGET_BRANCH = "codex/autonomous-continuation-weights-20261209-6c82"
BASE = "blueprint/evidence/autonomous-continuation-weights-6c82"
REPORT_PATH = BASE + "/verification.json"
MANIFEST_PATH = BASE + "/packet-inventory.json"
PROOF = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
PROOF_TREE = "7d1726b6d7281e35fbdc07643c663a1911e01eef"
PRODUCER_COMMIT = "744c6536cb06e1efc184e710bc6bf053339de66e"
PRODUCER_TREE = "960ff04676faa3ea55f2ec326a3bb76d97f3edba"
RUN, ATTEMPT, JOB, WORKFLOW = 48219482730, 1, 148015680289, 446290296
ARTIFACT = 16246266831
ARTIFACT_NAME = "autonomous-weights-cached-raw-6c82-48219482730-1"
ZIP_BYTES = 83185535
ZIP_SHA256 = "54f569988f549bc5b6eb2c0ebc75a81b75bb5806f94103251315cecdf36a6fa9"
PART_BYTES = 128 * 1024
PART_COUNT = 635

# Root fills these only after actual independent acceptance and publication of
# the exact accepted report plus complete, reviewed v3 manifest at this parent.
APPROVED_PARENT = "3adb8bdc5c2ea91fd6484e4f4bf11093d039cb51"
ACCEPTED_REPORT_SHA256 = "45c79ef4b0bf7584685f78efe42575fdc3bd43ba9b5eabc66f242c5dd4d2157d"
MANIFEST_SHA256 = "2afdaee948a34b0477649170079d352180f6eb6f938f22c52d219b57c15ef682"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def no_duplicates(items):
    value = {}
    for key, item in items:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def decode(data):
    return json.loads(data, object_pairs_hook=no_duplicates)


def config():
    for name, value, length in (
        ("APPROVED_PARENT", APPROVED_PARENT, 40),
        ("ACCEPTED_REPORT_SHA256", ACCEPTED_REPORT_SHA256, 64),
        ("MANIFEST_SHA256", MANIFEST_SHA256, 64),
    ):
        require(isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{length}}}", value),
                "Draft remains blocked: actual immutable pin is unset: " + name)
    require((ZIP_BYTES + PART_BYTES - 1) // PART_BYTES == PART_COUNT
            and ZIP_BYTES - (PART_COUNT - 1) * PART_BYTES == 85887,
            "Incorrect fixed v3 partition")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(NoRedirect)


def request(url, token=None):
    headers = {"User-Agent": "jain-6c82-reviewed-v3-raw-publisher"}
    if token is not None:
        require(url.startswith(f"https://api.github.com/repos/{REPOSITORY}/"),
                "Authenticated request is outside the fixed repository API")
        headers.update(Authorization="Bearer " + token, Accept="application/vnd.github+json",
                       **{"X-GitHub-Api-Version": "2022-11-28"})
    try:
        return OPENER.open(urllib.request.Request(url, headers=headers), timeout=60)
    except urllib.error.HTTPError as error:
        if error.code in (301, 302, 303, 307, 308):
            return error
        raise ValueError(f"Provider request failed with HTTP status {error.code}") from None
    except urllib.error.URLError:
        raise ValueError("Provider request failed; no automatic retry was attempted") from None


def api(endpoint, token):
    with request(f"https://api.github.com/repos/{REPOSITORY}/{endpoint}", token) as response:
        require(response.status == 200, "Unexpected API status or redirect")
        data = response.read(2 * 1024 * 1024 + 1)
    require(len(data) <= 2 * 1024 * 1024, "Primary metadata exceeds its bound")
    return decode(data)


def authenticate_provider(token):
    run = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}", token)
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["head_sha"] == PRODUCER_COMMIT and run["head_commit"]["tree_id"] == PRODUCER_TREE
            and run["head_repository"]["full_name"] == REPOSITORY
            and run["head_branch"] == "evidence/autonomous-weights-6c82-quiet-check"
            and run["event"] == "push" and run["workflow_id"] == WORKFLOW
            and run["path"] == ".github/workflows/autonomous-weights-cached-check-6c82.yml"
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Original producer run identity or successful outcome differs")
    jobs = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100", token)
    matched = [job for job in jobs["jobs"] if job["id"] == JOB]
    require(len(matched) == 1, "Original producer job is absent or ambiguous")
    job = matched[0]
    require(job["run_id"] == RUN and job["head_sha"] == PRODUCER_COMMIT
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Original job identity or outcome differs")
    for name in (
        "Run unchanged common incremental and fresh eight-root checks",
        "Package raw fresh evidence without the borrowed cache",
        "Publish compact raw evidence and cache qualification",
    ):
        steps = [step for step in job["steps"] if step["name"] == name]
        require(len(steps) == 1 and steps[0]["conclusion"] == "success",
                "Required original compiler/pack/upload step did not succeed")
    artifact = api(f"actions/artifacts/{ARTIFACT}", token)
    require(artifact["id"] == ARTIFACT and artifact["name"] == ARTIFACT_NAME
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA256
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == PRODUCER_COMMIT,
            "Original provider artifact metadata differs")


def download_original(destination, token):
    url = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip"
    response = request(url, token)
    for _ in range(5):
        if response.status == 200:
            break
        require(response.status in (301, 302, 303, 307, 308), "Unexpected original ZIP download status")
        location = urllib.parse.urljoin(url, response.headers.get("Location", ""))
        response.close()
        parsed = urllib.parse.urlsplit(location)
        host = parsed.hostname or ""
        require(parsed.scheme == "https" and parsed.port in (None, 443)
                and parsed.username is None and parsed.password is None
                and any(host.endswith(suffix) for suffix in (
                    ".blob.core.windows.net", ".githubusercontent.com", ".amazonaws.com")),
                "Original ZIP redirect is outside approved HTTPS storage hosts")
        url = location
        response = request(url)  # Fresh unauthenticated request: no token follows a redirect.
    require(response.status == 200, "Too many original ZIP redirects")
    actual, size = hashlib.sha256(), 0
    with response, destination.open("xb") as output:
        while chunk := response.read(1024 * 1024):
            size += len(chunk)
            require(size <= ZIP_BYTES, "Original ZIP exceeds its exact byte count")
            actual.update(chunk)
            output.write(chunk)
    require(size == ZIP_BYTES and actual.hexdigest() == ZIP_SHA256,
            "Original ZIP byte authentication failed")


def accepted_parts(report_bytes, manifest_bytes):
    require(len(report_bytes) <= 32 * 1024 * 1024 and sha(report_bytes) == ACCEPTED_REPORT_SHA256,
            "Actual accepted report bytes differ from their reviewed pin")
    require(len(manifest_bytes) <= 191 * 1024 and sha(manifest_bytes) == MANIFEST_SHA256,
            "Actual reviewed v3 manifest bytes differ or exceed its existing bound")
    report, manifest = decode(report_bytes), decode(manifest_bytes)
    require(report.get("accepted") is True
            and report.get("status") == "full-autonomous-coefficient-theorem-evidence-accepted"
            and report["source"]["proof_head"] == PROOF
            and report["source"]["checked_commit"] == PROOF
            and report["source"]["proof_tree"] == PROOF_TREE
            and len(report["strict_order"]) == 8
            and report["actual_owned_output_companions_rehashed"] == 48
            and report["audit"]["origins"] == 7 and report["audit"]["required_public"] == 21,
            "Actual complete independent proof acceptance is missing")
    producer = report["producer"]
    require(all(producer[key] == value for key, value in {
        "run": RUN, "attempt": ATTEMPT, "job": JOB, "workflow_id": WORKFLOW,
        "commit": PRODUCER_COMMIT, "tree": PRODUCER_TREE,
    }.items()), "Accepted report refers to a different producer")
    require(report["artifact"] == {"id": ARTIFACT, "bytes": ZIP_BYTES, "digest": "sha256:" + ZIP_SHA256},
            "Accepted report refers to different original artifact bytes")
    require(manifest["schema"] == "jain-6c82-compact-publication/v3"
            and manifest["state"] == "complete-actual-inputs"
            and manifest["acceptance_scope"] == "transport-only-no-proof-acceptance"
            and manifest["proof_commit"] == PROOF and manifest["producer"] == producer,
            "Manifest is not the exact reviewed v3 proof/producer packet")
    require(all(manifest["artifact"][key] == value for key, value in report["artifact"].items())
            and manifest["artifact"]["actual_original_zip_bytes_verified"] is True,
            "Manifest original artifact binding is incomplete")
    verification = manifest["files"]["verification.json"]
    require(verification["state"] == "ready"
            and verification["decoded"]["sha256"] == ACCEPTED_REPORT_SHA256,
            "Manifest does not preserve this exact actual accepted report")
    raw = manifest["files"]["raw/provider-compact.zip"]
    require(raw["state"] == "ready" and raw["encoding"] == "identity"
            and raw["decoded"] == {"bytes": ZIP_BYTES, "sha256": ZIP_SHA256}
            and len(raw["storage"]) == PART_COUNT,
            "Manifest raw ZIP does not use the unchanged exact v3 partition")
    parts = raw["storage"]
    for index, part in enumerate(parts):
        require(set(part) == {"path", "bytes", "sha256"}
                and part["path"] == f"raw/provider-compact.zip.part-{index:05d}"
                and type(part["bytes"]) is int
                and part["bytes"] == min(PART_BYTES, ZIP_BYTES - index * PART_BYTES)
                and re.fullmatch("[0-9a-f]{64}", part["sha256"]),
                "Manifest raw part path, order, exact size or SHA256 is invalid")
    return parts


def graft_raw_tree(git, parent_tree, part_blobs):
    """Rebuild only raw's ancestry, retaining every other entry by object ID.

    Direct ls-tree reads inspect tree entries only. --missing permits preserved
    objects that are intentionally absent from this partial clone; no index or
    whole-tree object-completeness check is introduced.
    """
    prefix = BASE + "/raw/"
    require(set(part_blobs) == {prefix + f"provider-compact.zip.part-{i:05d}" for i in range(PART_COUNT)},
            "Tree graft is outside the exact635 raw paths")
    require(all(re.fullmatch("[0-9a-f]{40}", oid) for oid in part_blobs.values()),
            "Invalid verified raw Git blob identity")
    valid_modes = {b"040000": b"tree", b"100644": b"blob", b"100755": b"blob",
                   b"120000": b"blob", b"160000": b"commit"}

    def direct(tree):
        entries = {}
        if tree is None:
            return entries
        for record in filter(None, git("ls-tree", "-z", tree).split(b"\0")):
            metadata, name = record.split(b"\t", 1)
            mode, kind, oid = metadata.split()
            require(name and b"/" not in name and name not in entries
                    and valid_modes.get(mode) == kind and re.fullmatch(b"[0-9a-f]{40}", oid),
                    "Invalid, duplicate or unsupported direct Git tree entry")
            entries[name] = (mode, kind, oid, record)
        return entries

    def descend(tree, components):
        entries = direct(tree)
        if components:
            name = components[0].encode("ascii")
            previous = entries.get(name)
            require(previous is None or previous[:2] == (b"040000", b"tree"),
                    "Raw ancestry collides with a non-directory Git entry")
            child = descend(previous[2].decode() if previous else None, components[1:])
            record = b"040000 tree " + child.encode() + b"\t" + name
            entries[name] = (b"040000", b"tree", child.encode(), record)
        else:
            for path, oid in sorted(part_blobs.items()):
                name = path[len(prefix):].encode("ascii")
                require(name not in entries, "An original raw path exists; tree graft cannot overwrite it")
                record = b"100644 blob " + oid.encode() + b"\t" + name
                entries[name] = (b"100644", b"blob", oid.encode(), record)
        body = b"".join(entry[3] + b"\0" for entry in entries.values())
        return git("mktree", "--missing", "-z", data=body).decode().strip()

    return descend(parent_tree, (BASE + "/raw").split("/"))


def publish(temp, token, controller):
    env = os.environ.copy()
    authorization = base64.b64encode(f"x-access-token:{token}".encode()).decode()
    env.update(PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0", GIT_CONFIG_COUNT="1",
               GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
               GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + authorization,
               GIT_AUTHOR_NAME="github-actions[bot]", GIT_COMMITTER_NAME="github-actions[bot]",
               GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
               GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
    repo = temp / "publication.git"
    subprocess.run(["git", "init", "--bare", "--quiet", str(repo)], check=True, env=env,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    def git(*args, data=None):
        result = subprocess.run(["git", "-C", str(repo), *args], input=data, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(result.returncode == 0, "Git operation failed; inspect state before retry: " + args[0])
        return result.stdout
    ref = "refs/heads/" + TARGET_BRANCH
    git("remote", "add", "origin", f"https://github.com/{REPOSITORY}.git")
    def remote_head():
        lines = git("ls-remote", "--heads", "origin", ref).decode().splitlines()
        require(len(lines) == 1 and len(lines[0].split()) == 2 and lines[0].split()[1] == ref,
                "Owned PR branch is absent or ambiguous")
        return lines[0].split()[0]
    require(remote_head() == APPROVED_PARENT, "Owned PR branch is not at the approved parent")
    git("fetch", "--filter=blob:none", "--depth=1", "--no-tags", "origin", ref)
    require(git("rev-parse", "FETCH_HEAD").decode().strip() == APPROVED_PARENT,
            "Fetched publication parent changed")
    require(git("rev-parse", "--show-object-format").decode().strip() == "sha1", "Unexpected Git object format")
    report_bytes = git("show", APPROVED_PARENT + ":" + REPORT_PATH)
    manifest_bytes = git("show", APPROVED_PARENT + ":" + MANIFEST_PATH)
    parts = accepted_parts(report_bytes, manifest_bytes)
    expected_paths = {BASE + "/" + part["path"] for part in parts}
    prior_paths = set(filter(None, git("ls-tree", "-r", "--name-only", APPROVED_PARENT,
                                     "--", BASE + "/raw/").decode().splitlines()))
    require(not prior_paths & expected_paths, "A designated raw part already exists; no overwrites are allowed")
    authenticate_provider(token)
    original = temp / "provider-original.zip"
    download_original(original, token)
    actual_blobs, total, joined = {}, 0, hashlib.sha256()
    with original.open("rb") as stream:
        for index, part in enumerate(parts):
            data = stream.read(part["bytes"])
            require(len(data) == part["bytes"] and sha(data) == part["sha256"],
                    "Original ZIP partition differs from the reviewed manifest")
            with (temp / f"part-{index:05d}").open("xb") as output:
                output.write(data)
            actual_blobs[BASE + "/" + part["path"]] = blob_sha(data)
        require(stream.read(1) == b"", "Unexpected original ZIP trailing bytes")
    for index, part in enumerate(parts):
        data = (temp / f"part-{index:05d}").read_bytes()
        require(len(data) == part["bytes"] and sha(data) == part["sha256"], "A prepared part changed")
        joined.update(data)
        total += len(data)
    require(total == ZIP_BYTES and joined.hexdigest() == ZIP_SHA256,
            "Ordered v3 parts do not reconstruct the exact original provider ZIP")
    for index, part in enumerate(parts):
        path = BASE + "/" + part["path"]
        data = (temp / f"part-{index:05d}").read_bytes()
        require(sha(data) == part["sha256"], "Part changed before Git object creation")
        oid = git("hash-object", "-w", "--no-filters", "--stdin", data=data).decode().strip()
        require(oid == actual_blobs[path], "Git transformed the exact raw bytes")
    parent_tree = git("rev-parse", APPROVED_PARENT + "^{tree}").decode().strip()
    tree = graft_raw_tree(git, parent_tree, actual_blobs)
    raw_diff = git("diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", "-z", APPROVED_PARENT, tree)
    fields = raw_diff.decode().split("\0")
    require(fields[-1] == "" and len(fields[:-1]) == PART_COUNT * 2, "Not exactly635 new raw-file changes")
    changed = dict(zip(fields[:-1][1::2], fields[:-1][::2]))
    require(changed == {path: "A" for path in expected_paths}, "Raw-only publication write scope differs")
    actual_tree = {}
    for row in filter(None, git("ls-tree", "-r", "-z", tree, "--", BASE + "/raw/").decode().split("\0")):
        metadata, path = row.split("\t", 1)
        if path in expected_paths:
            mode, kind, oid = metadata.split()
            require(mode == "100644" and kind == "blob", "Unexpected raw part tree entry")
            actual_tree[path] = oid
    require(actual_tree == actual_blobs, "Committed tree differs from the verified raw Git blobs")
    require(git("show", tree + ":" + REPORT_PATH) == report_bytes
            and git("show", tree + ":" + MANIFEST_PATH) == manifest_bytes,
            "Accepted report or complete v3 manifest changed")
    require(remote_head() == APPROVED_PARENT, "Owned PR branch advanced; stop without force or rebase")
    commit = git("commit-tree", tree, "-p", APPROVED_PARENT,
                 data=b"Preserve exact accepted autonomous weights v3 original ZIP parts\n").decode().strip()
    git("push", "origin", commit + ":" + ref)  # One normal fast-forward push, never forced or retried.
    require(remote_head() == commit, "Push outcome needs inspection; do not retry blindly")
    blob_inventory = json.dumps(actual_blobs, sort_keys=True, separators=(",", ":")).encode()
    print(json.dumps({"publication_commit": commit, "publication_tree": tree,
                      "publication_parent": APPROVED_PARENT, "publication_branch": TARGET_BRANCH,
                      "publisher_controller": controller, "proof_source": PROOF,
                      "provider_artifact": ARTIFACT, "provider_bytes": ZIP_BYTES, "provider_sha256": ZIP_SHA256,
                      "part_count": PART_COUNT, "part_bytes": PART_BYTES, "last_part_bytes": 85887,
                      "raw_git_blob_inventory_sha256": sha(blob_inventory),
                      "accepted_report_sha256": ACCEPTED_REPORT_SHA256, "manifest_sha256": MANIFEST_SHA256,
                      "acceptance": "transport only; actual proof acceptance was a pinned prerequisite",
                      "independent_roundtrip_replay": "required"}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-config", action="store_true")
    args = parser.parse_args()
    config()
    if args.check_config:
        print("Immutable pins are present; actual accepted report/manifest/provider authentication still remains.")
        return
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == "refs/heads/" + CONTROLLER_BRANCH
            and os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong raw-publisher workflow context")
    controller = os.environ.get("GITHUB_SHA", "")
    require(re.fullmatch("[0-9a-f]{40}", controller)
            and os.environ.get("GITHUB_WORKFLOW_SHA") == controller, "Publisher workflow identity differs")
    checkout = Path(__file__).resolve().parents[2]
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip() == controller,
            "Publisher checkout differs from its immutable workflow commit")
    token = os.environ.get("GH_TOKEN", "")
    require(bool(token), "GitHub token is unavailable")
    require(shutil.disk_usage(tempfile.gettempdir()).free >= ZIP_BYTES * 4 + 268435456,
            "Insufficient temporary space for original ZIP, parts and Git objects")
    with tempfile.TemporaryDirectory(prefix="jain-6c82-reviewed-v3-parts-") as directory:
        publish(Path(directory), token, controller)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"Raw publisher stopped: {type(error).__name__}: {error}", file=sys.stderr)
        raise SystemExit(1)
