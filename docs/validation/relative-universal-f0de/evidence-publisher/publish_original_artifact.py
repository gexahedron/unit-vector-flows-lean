#!/usr/bin/env python3
"""Publish one pinned original Actions ZIP; never qualify a Lean proof."""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
PUBLISHER_BRANCH = "codex/relative-universal-evidence-publish-f0de"
TARGET_BRANCH = "codex/relative-universal-reviews-f0de"
SOURCE_WORKFLOW_ID = 447792389
SOURCE_WORKFLOW_PATH = ".github/workflows/relative-universal-onto-f0de.yml"
PUBLISHER_WORKFLOW_PATH = ".github/workflows/relative-universal-evidence-publish-f0de.yml"
DESTINATION_PREFIX = "docs/validation/relative-universal-f0de/original-artifacts/"
SCHEMA = "relative-universal-original-artifact-publisher-v1"
MAX_ZIP_BYTES = 64 * 1024 * 1024
MAX_ZIP_UNCOMPRESSED_BYTES = 128 * 1024 * 1024
API_PREFIX = f"repos/{REPOSITORY}/"
API_VERSION = "2022-11-28"


class PublishError(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise PublishError(message)


def strict_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def reject_constant(value: str) -> None:
    raise PublishError("Non-finite JSON constant")


def parse_json(raw: bytes) -> object:
    return json.loads(raw, object_pairs_hook=strict_object, parse_constant=reject_constant)


def exact_keys(value: object, keys: set[str], label: str) -> dict:
    require(type(value) is dict and set(value) == keys, f"Unexpected {label} schema")
    return value


def hex_string(value: object, length: int, label: str) -> str:
    require(type(value) is str and re.fullmatch(rf"[0-9a-f]{{{length}}}", value) is not None,
            f"Invalid {label}")
    return value


def positive_int(value: object, label: str) -> int:
    require(type(value) is int and value > 0, f"Invalid {label}")
    return value


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def git_blob_id(path: Path) -> str:
    digest = hashlib.sha1(f"blob {path.stat().st_size}\0".encode("ascii"))
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def destination_path(artifact: dict) -> str:
    return (DESTINATION_PREFIX + f"run-{artifact['run_id']}-"
            f"attempt-{artifact['run_attempt']}-artifact-{artifact['artifact_id']}.zip")


def validate_manifest(value: object) -> dict:
    manifest = exact_keys(value, {
        "schema", "ready_to_publish", "publication_only", "repository",
        "publisher_branch", "target_branch", "expected_target_parent_sha",
        "publisher_script_sha256", "publisher_workflow_sha256",
        "accepted_readback_sha256", "artifact", "destination_path",
    }, "manifest")
    require(manifest["schema"] == SCHEMA, "Wrong manifest schema")
    require(manifest["ready_to_publish"] is True, "Manifest is unbound; publication disabled")
    require(manifest["publication_only"] is True, "Publisher cannot grant proof acceptance")
    require(manifest["repository"] == REPOSITORY, "Repository is fixed")
    require(manifest["publisher_branch"] == PUBLISHER_BRANCH, "Publisher branch is fixed")
    require(manifest["target_branch"] == TARGET_BRANCH, "Destination branch is fixed")
    hex_string(manifest["expected_target_parent_sha"], 40, "reviewed destination parent")
    for key in ("publisher_script_sha256", "publisher_workflow_sha256", "accepted_readback_sha256"):
        hex_string(manifest[key], 64, key)
    artifact = exact_keys(manifest["artifact"], {
        "artifact_id", "run_id", "run_attempt", "proof_sha", "name", "size_bytes", "sha256",
    }, "artifact")
    for key in ("artifact_id", "run_id", "run_attempt", "size_bytes"):
        positive_int(artifact[key], key)
    require(artifact["size_bytes"] <= MAX_ZIP_BYTES, "Artifact exceeds the reviewed size bound")
    hex_string(artifact["proof_sha"], 40, "proof commit")
    hex_string(artifact["sha256"], 64, "original ZIP digest")
    require(artifact["name"] == f"relative-universal-f0de-{artifact['run_id']}-{artifact['run_attempt']}",
            "Unexpected original artifact name")
    require(manifest["destination_path"] == destination_path(artifact), "Destination must be the derived owned ZIP path")
    return manifest


def check_actions_context(env: dict[str, str]) -> None:
    require(env.get("GITHUB_ACTIONS") == "true", "Only the reviewed Actions job may publish")
    require(env.get("GITHUB_EVENT_NAME") == "push", "Publisher requires a push event")
    require(env.get("GITHUB_REPOSITORY") == REPOSITORY, "Unexpected Actions repository")
    require(env.get("GITHUB_REPOSITORY_ID") == str(REPOSITORY_ID), "Unexpected repository identity")
    require(env.get("GITHUB_REF") == "refs/heads/" + PUBLISHER_BRANCH, "Unexpected publisher ref")
    hex_string(env.get("GITHUB_SHA"), 40, "publisher source commit")
    require(bool(env.get("GH_TOKEN")), "Standard Actions GH_TOKEN is required")


def validate_provider(manifest: dict, artifact: object, run: object) -> None:
    require(type(artifact) is dict and type(run) is dict, "Malformed provider metadata")
    expected = manifest["artifact"]
    require(type(artifact.get("id")) is int and artifact["id"] == expected["artifact_id"], "Artifact ID mismatch")
    require(artifact.get("name") == expected["name"], "Artifact name mismatch")
    require(type(artifact.get("size_in_bytes")) is int and artifact["size_in_bytes"] == expected["size_bytes"],
            "Provider ZIP size mismatch")
    require(artifact.get("digest") == "sha256:" + expected["sha256"], "Provider ZIP digest mismatch")
    require(artifact.get("expired") is False, "Original artifact is expired")
    url = f"https://api.github.com/{API_PREFIX}actions/artifacts/{expected['artifact_id']}"
    require(artifact.get("url") == url and artifact.get("archive_download_url") == url + "/zip",
            "Unexpected provider archive location")
    origin = artifact.get("workflow_run")
    require(type(origin) is dict, "Missing original workflow binding")
    require(type(origin.get("id")) is int and origin["id"] == expected["run_id"], "Artifact run mismatch")
    require(origin.get("head_sha") == expected["proof_sha"], "Artifact proof head mismatch")
    for key in ("repository_id", "head_repository_id"):
        require(type(origin.get(key)) is int and origin[key] == REPOSITORY_ID, "Fork or repository identity mismatch")
    for key, value in (("id", expected["run_id"]), ("run_attempt", expected["run_attempt"]),
                       ("workflow_id", SOURCE_WORKFLOW_ID)):
        require(type(run.get(key)) is int and run[key] == value, f"Provider {key} mismatch")
    require(run.get("head_sha") == expected["proof_sha"], "Workflow proof head mismatch")
    require(run.get("path") == SOURCE_WORKFLOW_PATH, "Unexpected original workflow path")
    require(run.get("status") == "completed" and run.get("conclusion") == "success", "Original proof workflow did not succeed")
    for key in ("repository", "head_repository"):
        repository = run.get(key)
        require(type(repository) is dict and repository.get("full_name") == REPOSITORY
                and type(repository.get("id")) is int and repository["id"] == REPOSITORY_ID,
                "Workflow repository identity mismatch")


def verify_zip(path: Path, artifact: dict) -> list[dict]:
    require(path.stat().st_size == artifact["size_bytes"], "Downloaded ZIP size mismatch")
    require(sha256_file(path) == artifact["sha256"], "Downloaded ZIP hash mismatch")
    with zipfile.ZipFile(path) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        require(len(entries) == 2 and set(names) == {"evidence.tar.gz", "evidence.sha256"}, "Unexpected original ZIP members")
        require(sum(entry.file_size for entry in entries) <= MAX_ZIP_UNCOMPRESSED_BYTES, "ZIP member-size bound exceeded")
        for entry in entries:
            require(not entry.is_dir() and not (entry.flag_bits & 1), "Directory or encrypted ZIP member")
            require((entry.external_attr >> 16) & 0o170000 != 0o120000, "ZIP symlink is not permitted")
            require(not PurePosixPath(entry.filename).is_absolute() and ".." not in PurePosixPath(entry.filename).parts,
                    "Unsafe ZIP member name")
        require(archive.testzip() is None, "Original ZIP CRC verification failed")
        return [{"name": entry.filename, "size_bytes": entry.file_size,
                 "compressed_size_bytes": entry.compress_size, "crc32_hex": f"{entry.CRC:08x}"}
                for entry in entries]


class GitHub:
    def __init__(self, work: Path, env: dict[str, str]):
        self.work = work
        self.env = dict(env)
        for key in ("GH_DEBUG", "GH_FORCE_TTY", "GIT_TRACE", "GIT_TRACE_CURL", "GIT_CURL_VERBOSE"):
            self.env.pop(key, None)
        self.env["GH_HOST"] = "github.com"
        self.env["GH_PROMPT_DISABLED"] = "1"
        self.serial = 0
        self.trees: dict[str, dict[str, dict]] = {}

    def command(self, method: str, suffix: str, accept: str = "application/vnd.github+json") -> list[str]:
        require(method in {"GET", "POST", "PATCH"}, "Unsupported API method")
        require(suffix and not suffix.startswith("/") and ".." not in suffix and ":" not in suffix,
                "Invalid fixed API suffix")
        return ["gh", "api", "--hostname", "github.com", "--method", method,
                "--header", "Accept: " + accept, "--header", "X-GitHub-Api-Version: " + API_VERSION,
                API_PREFIX + suffix]

    def request(self, method: str, suffix: str, payload: dict | None = None) -> dict:
        command = self.command(method, suffix)
        if payload is not None:
            self.serial += 1
            request = self.work / f"request-{self.serial}.json"
            request.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
            command += ["--input", str(request)]
        result = subprocess.run(command, env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                timeout=900, check=False)
        require(result.returncode == 0, f"GitHub {method} request failed; no automatic retry ({suffix})")
        response = parse_json(result.stdout)
        require(type(response) is dict, "Expected one GitHub API object")
        return response

    def download(self, suffix: str, destination: Path, accept: str = "application/vnd.github+json") -> None:
        with destination.open("xb") as output:
            result = subprocess.run(self.command("GET", suffix, accept), env=self.env, stdout=output,
                                    stderr=subprocess.PIPE, timeout=900, check=False)
        require(result.returncode == 0, f"GitHub download failed; no automatic retry ({suffix})")

    def branch_head(self) -> str:
        result = self.request("GET", "git/ref/heads/" + TARGET_BRANCH)
        require(result.get("ref") == "refs/heads/" + TARGET_BRANCH, "Wrong destination ref returned")
        obj = result.get("object")
        require(type(obj) is dict and obj.get("type") == "commit", "Destination ref is not a commit")
        return hex_string(obj.get("sha"), 40, "destination head")

    def tree(self, sha: str | None) -> dict[str, dict]:
        if sha is None:
            return {}
        if sha not in self.trees:
            result = self.request("GET", "git/trees/" + hex_string(sha, 40, "tree ID"))
            require(result.get("sha") == sha and result.get("truncated") is False, "Incomplete or mismatched tree")
            entries = result.get("tree")
            require(type(entries) is list, "Missing tree inventory")
            parsed = {}
            for entry in entries:
                name = entry.get("path")
                require(type(name) is str and name not in parsed and "/" not in name, "Ambiguous direct tree entry")
                parsed[name] = {key: entry[key] for key in ("mode", "type", "sha")}
            self.trees[sha] = parsed
        return self.trees[sha]

    def require_absent(self, root: str, path: str) -> None:
        current = root
        parts = path.split("/")
        for index, part in enumerate(parts):
            entry = self.tree(current).get(part)
            if entry is None:
                return
            require(index < len(parts) - 1, "Destination ZIP already exists; no overwrite")
            require(entry["type"] == "tree" and entry["mode"] == "040000", "Destination ancestor is not a directory")
            current = entry["sha"]

    def verify_only_addition(self, before: str | None, after: str, parts: list[str], blob: str) -> None:
        old, new = self.tree(before), self.tree(after)
        name = parts[0]
        require({k: v for k, v in old.items() if k != name} == {k: v for k, v in new.items() if k != name},
                "Unexpected sibling-tree change")
        entry = new.get(name)
        if len(parts) == 1:
            require(name not in old and entry == {"mode": "100644", "type": "blob", "sha": blob},
                    "Tree must add exactly one new ordinary ZIP file")
            return
        require(entry is not None and entry["mode"] == "040000" and entry["type"] == "tree", "New ancestor is not a directory")
        previous = old.get(name)
        require(previous is None or (previous["mode"] == "040000" and previous["type"] == "tree"), "Original ancestor is not a directory")
        self.verify_only_addition(None if previous is None else previous["sha"], entry["sha"], parts[1:], blob)


def save_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def publish(manifest: dict, manifest_path: Path, work: Path) -> dict:
    check_actions_context(os.environ)
    require(sha256_file(Path(__file__)) == manifest["publisher_script_sha256"], "Publisher source identity mismatch")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    require(sha256_file(workspace / PUBLISHER_WORKFLOW_PATH) == manifest["publisher_workflow_sha256"], "Workflow identity mismatch")
    work.mkdir(parents=True, exist_ok=False)
    api = GitHub(work, os.environ)
    artifact = manifest["artifact"]
    receipt = {"schema": SCHEMA, "publication_only": True, "proof_acceptance": False,
               "publisher_commit": os.environ["GITHUB_SHA"], "publisher_run_id": os.environ.get("GITHUB_RUN_ID"),
               "publisher_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "manifest_sha256": sha256_file(manifest_path), "manifest": manifest, "phase": "validated_manifest"}
    receipt_path = work / "publication-receipt.json"
    save_json(receipt_path, receipt)
    parent = api.branch_head()
    require(parent == manifest["expected_target_parent_sha"], "Review branch changed from the reviewed parent")
    original_commit = api.request("GET", "git/commits/" + parent)
    require(original_commit.get("sha") == parent, "Destination parent identity mismatch")
    base_tree = hex_string(original_commit["tree"]["sha"], 40, "parent tree")
    api.require_absent(base_tree, manifest["destination_path"])
    provider = api.request("GET", f"actions/artifacts/{artifact['artifact_id']}")
    run = api.request("GET", f"actions/runs/{artifact['run_id']}/attempts/{artifact['run_attempt']}")
    validate_provider(manifest, provider, run)
    save_json(work / "artifact-provider.json", provider)
    save_json(work / "run-provider.json", run)
    original_zip = work / "original-artifact.zip"
    api.download(f"actions/artifacts/{artifact['artifact_id']}/zip", original_zip)
    receipt["zip_members"] = verify_zip(original_zip, artifact)
    receipt.update(phase="verified_original_zip", parent_commit=parent, parent_tree=base_tree)
    save_json(receipt_path, receipt)
    require(api.branch_head() == parent, "Review branch changed during artifact verification")
    expected_blob = git_blob_id(original_zip)
    created_blob = api.request("POST", "git/blobs", {
        "encoding": "base64", "content": base64.b64encode(original_zip.read_bytes()).decode("ascii")})
    require(created_blob.get("sha") == expected_blob, "Created blob is not the original ZIP")
    remote_copy = work / "remote-blob-readback.zip"
    api.download("git/blobs/" + expected_blob, remote_copy, "application/vnd.github.raw+json")
    require(remote_copy.stat().st_size == artifact["size_bytes"] and sha256_file(remote_copy) == artifact["sha256"],
            "Remote ZIP blob readback mismatch")
    receipt.update(phase="verified_remote_blob", original_zip_git_blob=expected_blob)
    save_json(receipt_path, receipt)
    new_tree = api.request("POST", "git/trees", {"base_tree": base_tree, "tree": [
        {"path": manifest["destination_path"], "mode": "100644", "type": "blob", "sha": expected_blob}]})
    new_tree_sha = hex_string(new_tree.get("sha"), 40, "new tree")
    api.verify_only_addition(base_tree, new_tree_sha, manifest["destination_path"].split("/"), expected_blob)
    created_commit = api.request("POST", "git/commits", {
        "message": f"Preserve original relative-universal evidence artifact {artifact['artifact_id']}\n\n"
                   f"Run {artifact['run_id']} attempt {artifact['run_attempt']}\n"
                   f"Proof source {artifact['proof_sha']}\nZIP SHA256 {artifact['sha256']}\n"
                   f"Reviewed publication manifest SHA256 {receipt['manifest_sha256']}\n",
        "tree": new_tree_sha, "parents": [parent]})
    commit_sha = hex_string(created_commit.get("sha"), 40, "new commit")
    actual_commit = api.request("GET", "git/commits/" + commit_sha)
    require(actual_commit.get("sha") == commit_sha and actual_commit.get("tree", {}).get("sha") == new_tree_sha,
            "Created commit tree mismatch")
    require([entry.get("sha") for entry in actual_commit.get("parents", [])] == [parent], "Created commit parent mismatch")
    receipt.update(phase="verified_single_file_commit", new_tree=new_tree_sha, new_commit=commit_sha)
    save_json(receipt_path, receipt)
    require(api.branch_head() == parent, "Review branch race; refusing to update")
    receipt["phase"] = "nonforce_ref_update_attempted"
    save_json(receipt_path, receipt)
    result = api.request("PATCH", "git/refs/heads/" + TARGET_BRANCH, {"sha": commit_sha, "force": False})
    require(result.get("ref") == "refs/heads/" + TARGET_BRANCH and result.get("object", {}).get("sha") == commit_sha,
            "Unexpected ref update result")
    require(api.branch_head() == commit_sha, "Review branch changed after publication; inspect exact commit")
    receipt.update(phase="published_and_read_back", publication_succeeded=True,
                   branch=TARGET_BRANCH, only_added_path=manifest["destination_path"], forced=False)
    save_json(receipt_path, receipt)
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    args = parser.parse_args()
    try:
        manifest = validate_manifest(parse_json(args.manifest.read_bytes()))
        receipt = publish(manifest, args.manifest, args.work_dir)
    except (PublishError, OSError, KeyError, TypeError, ValueError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
        # No raw HTTP response, request body, token, or signed redirect URL is logged.
        message = str(error) if isinstance(error, PublishError) else type(error).__name__
        print("RELATIVE_UNIVERSAL_EVIDENCE_PUBLISH_FAILED " + json.dumps({"error": message, "proof_acceptance": False}), file=sys.stderr)
        return 1
    print("RELATIVE_UNIVERSAL_EVIDENCE_PUBLISH_SUMMARY " + json.dumps({
        "publication_succeeded": True, "proof_acceptance": False, "repository": REPOSITORY,
        "branch": TARGET_BRANCH, "commit": receipt["new_commit"], "path": receipt["only_added_path"],
        "artifact_id": manifest["artifact"]["artifact_id"], "zip_sha256": manifest["artifact"]["sha256"],
        "manifest_sha256": receipt["manifest_sha256"], "forced": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
