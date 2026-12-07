#!/usr/bin/env python3
"""Transport reviewed files to unreferenced GitHub blobs and one exact tree.

No native acceptance, commit creation, reference mutation, or arbitrary commands.
All target bytes are validated before the first POST. Python stdlib only.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import urllib.error
import urllib.request
import zlib

sys.dont_write_bytecode = True

REPOSITORY = "gexahedron/unit-vector-flows-lean"
HELPER_BRANCH = "codex/continuation-integration-tree-20261207-c61e"
WORKFLOW_PATH = ".github/workflows/continuation-integration-tree-c61e.yml"
SCRIPT_DIR = ".github/scripts/continuation-integration-tree-c61e"
CHECKER_SHA256 = "38fdfb1ecb675ba52d7120080df874a20cb25aeea0319a111c7e8d2e849e0d3b"
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
API_VERSION = "2022-11-28"
OWN_SOURCES = tuple(sorted(
    "JainFirst/Pairwise/NativeSelectedContinuationRegularity" + suffix + ".lean"
    for suffix in (
        "Local", "Global", "Data", "Selection", "Compact", "Moving", "Branes",
        "Ordinary", "CompactCases", "MovingSelected", "CompactEnds", "Incoming",
        "CompactSelected", "Paper", "Audit",
    )
))
TARGET_PATHS = tuple(sorted(OWN_SOURCES + (
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/evidence/native-continuation-regularity-consumer.md",
    "blueprint/evidence/native-continuation-regularity.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
)))
MAX_MANIFEST = 64 * 1024
MAX_RAW_FILE = 16 * 1024 * 1024
MAX_RAW_TOTAL = 64 * 1024 * 1024
MAX_COMPRESSED_TOTAL = 6 * 1024 * 1024
MAX_CHUNKS = 128
MAX_CHUNK = 65536
MAX_HTTP_RESPONSE = 9 * 1024 * 1024
MAX_TREE_ENTRIES = 100000


class Rejected(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def exact_keys(value, keys, label):
    require(type(value) is dict and set(value) == set(keys), "Invalid fields: " + label)


def oid(value, label, size=40):
    require(type(value) is str and re.fullmatch("[0-9a-f]{" + str(size) + "}", value),
            "Invalid digest: " + label)
    return value


def size(value, maximum, label, minimum=1):
    require(type(value) is int and minimum <= value <= maximum, "Invalid size: " + label)
    return value


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def parse_json(raw, label):
    try:
        return json.loads(raw, object_pairs_hook=no_duplicates,
                          parse_constant=lambda _: (_ for _ in ()).throw(Rejected("Nonfinite JSON")))
    except (ValueError, UnicodeError) as error:
        raise Rejected("Invalid JSON: " + label) from error


def read_regular(path, maximum, label):
    require(not path.is_symlink() and stat.S_ISREG(path.stat().st_mode),
            "Expected regular file: " + label)
    require(path.stat().st_size <= maximum, "Input exceeds bound: " + label)
    with path.open("rb") as handle:
        raw = handle.read(maximum + 1)
    require(len(raw) <= maximum, "Input exceeds bound: " + label)
    return raw


def load_manifest(script_dir, expected_sha, uploader_sha):
    """Return the manifest and all verified raw files; never uses the network."""
    oid(expected_sha, "manifest", 64)
    require(not script_dir.is_symlink(), "Symlink script directory")
    raw_manifest = read_regular(script_dir / "manifest.json", MAX_MANIFEST, "manifest")
    require(digest(raw_manifest) == expected_sha, "Manifest SHA256 mismatch")
    manifest = parse_json(raw_manifest, "manifest")
    exact_keys(manifest, (
        "schema", "repository", "action", "publication_ready", "base", "proof",
        "expected_result_tree", "allowlist", "review_bindings", "files",
    ), "manifest")
    require(manifest["schema"] == "continuation-integration-transport-v1", "Manifest schema mismatch")
    require(manifest["repository"] == REPOSITORY, "Repository mismatch")
    require(manifest["action"] == "continuation-regularity", "Action mismatch")
    require(manifest["publication_ready"] is True, "Manifest is not reviewed publication-ready")
    require(manifest["allowlist"] == list(TARGET_PATHS), "Exact target allowlist mismatch")
    for label in ("base", "proof"):
        exact_keys(manifest[label], ("commit", "tree"), label)
        oid(manifest[label]["commit"], label + " commit")
        oid(manifest[label]["tree"], label + " tree")
    oid(manifest["expected_result_tree"], "expected result tree")
    review = manifest["review_bindings"]
    exact_keys(review, (
        "native_pass_report_sha256", "source_config_manifest_sha256",
        "integration_preservation_report_sha256", "checker_sha256", "uploader_sha256",
    ), "review bindings")
    for key, value in review.items():
        oid(value, key, 64)
    require(review["checker_sha256"] == CHECKER_SHA256, "Unreviewed checker identity")
    require(review["uploader_sha256"] == uploader_sha, "Uploader SHA256 mismatch")
    require(type(manifest["files"]) is list and len(manifest["files"]) == len(TARGET_PATHS),
            "Target file count mismatch")
    require(not (script_dir / "chunks").is_symlink() and (script_dir / "chunks").is_dir(),
            "Missing or symlink chunk directory")
    verified = {}
    seen_chunks = set()
    raw_total = compressed_total = 0
    for record in manifest["files"]:
        exact_keys(record, (
            "path", "mode", "old_git_blob", "old_mode", "raw_bytes", "sha256",
            "git_blob", "gzip_bytes", "gzip_sha256", "chunks",
        ), "file record")
        path = record["path"]
        require(type(path) is str and path in TARGET_PATHS and path not in verified,
                "Invalid or repeated target path")
        require(record["mode"] == "100644", "Target mode must be 100644")
        if record["old_git_blob"] is None:
            require(record["old_mode"] is None, "New target has an old mode")
        else:
            oid(record["old_git_blob"], "old blob")
            require(record["old_mode"] == "100644", "Changed base mode is not permitted")
        raw_size = size(record["raw_bytes"], MAX_RAW_FILE, "raw file")
        compressed_size = size(record["gzip_bytes"], MAX_COMPRESSED_TOTAL, "compressed file")
        raw_total += raw_size
        compressed_total += compressed_size
        require(raw_total <= MAX_RAW_TOTAL and compressed_total <= MAX_COMPRESSED_TOTAL,
                "Aggregate payload exceeds limits")
        oid(record["sha256"], "raw file", 64)
        oid(record["git_blob"], "file blob")
        oid(record["gzip_sha256"], "gzip", 64)
        chunks = record["chunks"]
        require(type(chunks) is list and 1 <= len(chunks) <= MAX_CHUNKS, "Invalid chunk list")
        encoded_parts = []
        for chunk in chunks:
            exact_keys(chunk, ("path", "bytes", "sha256"), "chunk")
            chunk_path = chunk["path"]
            require(type(chunk_path) is str and re.fullmatch(r"chunks/[0-9]{4}\.b64", chunk_path),
                    "Invalid chunk path")
            require(chunk_path not in seen_chunks, "Repeated chunk path")
            seen_chunks.add(chunk_path)
            require(len(seen_chunks) <= MAX_CHUNKS, "Too many chunks")
            chunk_size = size(chunk["bytes"], MAX_CHUNK, "chunk")
            require(chunk_size % 4 == 0, "Noncanonical base64 chunk length")
            oid(chunk["sha256"], "chunk", 64)
            encoded = read_regular(script_dir / chunk_path, MAX_CHUNK, chunk_path)
            require(len(encoded) == chunk_size and digest(encoded) == chunk["sha256"],
                    "Chunk bytes/hash mismatch")
            encoded_parts.append(encoded)
        encoded = b"".join(encoded_parts)
        try:
            compressed = base64.b64decode(encoded, validate=True)
        except ValueError as error:
            raise Rejected("Malformed base64") from error
        require(base64.b64encode(compressed) == encoded, "Noncanonical base64")
        require(len(compressed) == compressed_size and digest(compressed) == record["gzip_sha256"],
                "Compressed bytes/hash mismatch")
        try:
            decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
            raw = decoder.decompress(compressed, raw_size + 1)
        except zlib.error as error:
            raise Rejected("Invalid gzip stream") from error
        require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                "Incomplete, oversized, or concatenated gzip stream")
        require(len(raw) == raw_size and digest(raw) == record["sha256"], "Raw bytes/hash mismatch")
        require(git_blob(raw) == record["git_blob"], "Raw Git blob mismatch")
        verified[path] = raw
    require(set(verified) == set(TARGET_PATHS), "Missing target payload")
    actual_chunks = {"chunks/" + p.name for p in (script_dir / "chunks").iterdir()}
    require(actual_chunks == seen_chunks, "Undeclared chunk files")
    return manifest, verified


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise Rejected("Unexpected API redirect")


class GitHub:
    def __init__(self, token):
        require(type(token) is str and token and "\n" not in token and "\r" not in token,
                "Missing or invalid workflow token")
        self._token = token
        self._opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.post_counts = {"/git/blobs": 0, "/git/trees": 0}

    @staticmethod
    def authorize(method, endpoint, body):
        if method == "POST":
            require(endpoint in ("/git/blobs", "/git/trees") and type(body) is dict,
                    "Forbidden write endpoint")
        else:
            require(method == "GET" and body is None and (
                endpoint == "/git/ref/heads/main"
                or re.fullmatch(r"/git/commits/[0-9a-f]{40}", endpoint)
                or re.fullmatch(r"/git/trees/[0-9a-f]{40}\?recursive=1", endpoint)
            ), "Forbidden read endpoint")

    def request(self, method, endpoint, body=None):
        self.authorize(method, endpoint, body)
        payload = None if body is None else json.dumps(body, separators=(",", ":")).encode("utf-8")
        headers = {
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + self._token,
            "X-GitHub-Api-Version": API_VERSION,
            "User-Agent": "continuation-integration-tree-c61e",
        }
        if payload is not None:
            headers["Content-Type"] = "application/json"
            self.post_counts[endpoint] += 1
        request = urllib.request.Request(API_ROOT + endpoint, data=payload, headers=headers, method=method)
        try:
            with self._opener.open(request, timeout=45) as response:
                require(response.status == (201 if method == "POST" else 200), "Unexpected API status")
                raw = response.read(MAX_HTTP_RESPONSE + 1)
        except urllib.error.HTTPError as error:
            raise Rejected("GitHub API rejected request (HTTP " + str(error.code) + ")") from None
        except (urllib.error.URLError, TimeoutError, OSError):
            raise Rejected("GitHub API transport failed; remote object creation may be incomplete") from None
        require(len(raw) <= MAX_HTTP_RESPONSE, "API response exceeds bound")
        return parse_json(raw, "API response")


def checked_main(api, expected):
    ref = api.request("GET", "/git/ref/heads/main")
    require(type(ref) is dict and ref.get("ref") == "refs/heads/main", "Wrong main reference")
    obj = ref.get("object", {})
    require(type(obj) is dict and obj.get("type") == "commit" and obj.get("sha") == expected,
            "Main advanced or returned a different commit")


def commit_tree(api, pin):
    commit = api.request("GET", "/git/commits/" + pin["commit"])
    require(type(commit) is dict and commit.get("sha") == pin["commit"], "Commit identity mismatch")
    require(type(commit.get("tree")) is dict and commit["tree"].get("sha") == pin["tree"],
            "Commit tree identity mismatch")


def tree_leaves(api, tree_sha):
    response = api.request("GET", "/git/trees/" + tree_sha + "?recursive=1")
    require(type(response) is dict and response.get("sha") == tree_sha, "Tree identity mismatch")
    require(response.get("truncated") is False, "Truncated tree response")
    entries = response.get("tree")
    require(type(entries) is list and len(entries) <= MAX_TREE_ENTRIES, "Invalid tree entry count")
    leaves = {}
    seen = set()
    kinds = {"040000": "tree", "100644": "blob", "100755": "blob", "120000": "blob", "160000": "commit"}
    for entry in entries:
        require(type(entry) is dict, "Malformed tree entry")
        path = entry.get("path")
        require(type(path) is str and 0 < len(path) <= 4096 and "\0" not in path
                and all(part not in ("", ".", "..") for part in path.split("/"))
                and path not in seen, "Invalid or duplicate tree path")
        seen.add(path)
        mode = entry.get("mode")
        require(mode in kinds and entry.get("type") == kinds[mode], "Invalid tree mode/type")
        oid(entry.get("sha"), "tree entry")
        if mode != "040000":
            leaves[path] = {"mode": mode, "type": entry["type"], "sha": entry["sha"]}
    return leaves


def assemble(api, manifest, verified):
    """Only called after load_manifest has validated every file and chunk."""
    require(set(verified) == set(TARGET_PATHS), "Unverified payload scope")
    checked_main(api, manifest["base"]["commit"])
    commit_tree(api, manifest["base"])
    commit_tree(api, manifest["proof"])
    base = tree_leaves(api, manifest["base"]["tree"])
    proof = tree_leaves(api, manifest["proof"]["tree"])
    expected = dict(base)
    known_blobs = {record["sha"] for record in list(base.values()) + list(proof.values())
                   if record["type"] == "blob"}
    records = {record["path"]: record for record in manifest["files"]}
    for path in TARGET_PATHS:
        record = records[path]
        old = base.get(path)
        require(old == (None if record["old_git_blob"] is None else {
            "mode": record["old_mode"], "type": "blob", "sha": record["old_git_blob"],
        }), "Base file identity mismatch: " + path)
        target = {"mode": "100644", "type": "blob", "sha": record["git_blob"]}
        if path in OWN_SOURCES:
            require(proof.get(path) == target, "Owned Lean source differs from pinned proof: " + path)
        expected[path] = target
    file_results = []
    for path in TARGET_PATHS:
        record = records[path]
        reused = record["git_blob"] in known_blobs
        if not reused:
            response = api.request("POST", "/git/blobs", {
                "content": base64.b64encode(verified[path]).decode("ascii"), "encoding": "base64",
            })
            require(type(response) is dict and response.get("sha") == record["git_blob"],
                    "Created blob identity mismatch")
            known_blobs.add(record["git_blob"])
        file_results.append({key: record[key] for key in ("path", "mode", "raw_bytes", "sha256", "git_blob")}
                            | {"operation": "reuse_verified_object" if reused else "create_blob"})
    response = api.request("POST", "/git/trees", {
        "base_tree": manifest["base"]["tree"],
        "tree": [{"path": path, **expected[path]} for path in TARGET_PATHS],
    })
    wanted_tree = manifest["expected_result_tree"]
    require(type(response) is dict and response.get("sha") == wanted_tree, "Created full tree identity mismatch")
    actual = tree_leaves(api, wanted_tree)
    require(actual == expected, "Complete result tree leaf map mismatch")
    checked_main(api, manifest["base"]["commit"])
    changed = sorted(path for path in set(base) | set(actual) if base.get(path) != actual.get(path))
    require(set(changed) <= set(TARGET_PATHS), "Unexpected changed tree path")
    return {
        "base": manifest["base"], "proof": manifest["proof"], "result_tree": wanted_tree,
        "files": file_results, "base_leaf_count": len(base), "result_leaf_count": len(actual),
        "changed_paths": changed, "post_counts": api.post_counts,
        "main_verified_before_and_after": True, "all_inputs_validated_before_post": True,
        "review_bindings": manifest["review_bindings"],
    }


def event_context(repo_root):
    require(os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Unexpected workflow event")
    event = parse_json(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), 1024 * 1024, "event"), "event")
    require(type(event) is dict and event.get("repository", {}).get("full_name") == REPOSITORY,
            "Wrong event repository")
    pr = event.get("pull_request", {})
    require(type(pr) is dict and pr.get("head", {}).get("repo", {}).get("full_name") == REPOSITORY
            and pr.get("base", {}).get("repo", {}).get("full_name") == REPOSITORY,
            "Fork or malformed pull request")
    require(pr["head"].get("ref") == HELPER_BRANCH and pr["base"].get("ref") == "main",
            "Wrong helper or base branch")
    head = oid(pr["head"].get("sha"), "helper head")
    checked = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=repo_root,
                             check=True, capture_output=True, text=True, timeout=15)
    require(checked.stdout.strip() == head, "Checkout is not the event's exact helper head")
    result = {"helper_commit": head, "event_base_commit": oid(pr["base"].get("sha"), "event base")}
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        value = os.environ.get(key, "")
        require(re.fullmatch(r"[1-9][0-9]*", value), "Missing provider run identity")
        result[key.lower()] = value
    result["github_job"] = os.environ.get("GITHUB_JOB", "")
    result["github_workflow_ref"] = os.environ.get("GITHUB_WORKFLOW_REF", "")
    result["github_workflow_sha"] = os.environ.get("GITHUB_WORKFLOW_SHA", "")
    result["workflow_path"] = WORKFLOW_PATH
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    script = Path(__file__).absolute()
    script_dir = script.parent
    repo_root = script_dir.parents[2]
    require(script_dir == repo_root / SCRIPT_DIR, "Unexpected script location")
    require(script.resolve() == script, "Symlink script path")
    output_dir = Path(os.environ["RUNNER_TEMP"]) / "continuation-tree-result-c61e"
    output_dir.mkdir(parents=False, exist_ok=True)
    require(not output_dir.is_symlink(), "Symlink result directory")
    output = output_dir / "tree-result.json"
    require(not output.exists() and not output.is_symlink(), "Refusing to overwrite result")
    result = {
        "schema": "continuation-integration-tree-result-v1", "repository": REPOSITORY,
        "result": "FAIL_TRANSPORT_ONLY", "native_acceptance_created": False,
        "integration_acceptance_created": False, "candidate_complete": False,
        "commit_writes": False, "reference_writes": False,
    }
    exit_code = 1
    try:
        uploader_sha = digest(read_regular(script, 64 * 1024, "uploader"))
        result.update(event_context(repo_root))
        manifest, verified = load_manifest(script_dir, args.manifest_sha256, uploader_sha)
        require(result["event_base_commit"] == manifest["base"]["commit"], "Event base differs from reviewed base")
        api = GitHub(os.environ.get("GITHUB_TOKEN", ""))
        result.update(assemble(api, manifest, verified))
        result.update({"result": "PASS_TREE_ASSEMBLY_ONLY", "manifest_sha256": args.manifest_sha256,
                       "uploader_sha256": uploader_sha})
        exit_code = 0
    except Rejected as error:
        result["error"] = str(error)
    except Exception as error:
        result["error"] = "Unexpected local failure: " + type(error).__name__
    with output.open("x", encoding="utf-8") as handle:
        json.dump(result, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print(result["result"])
    if exit_code:
        print(result["error"])
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
