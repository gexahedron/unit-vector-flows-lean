#!/usr/bin/env python3
"""Reconstruct six reviewed blueprint files and create unreferenced Git blobs.

This transport job does not create commits, update refs, or accept mathematics.
The original proof and every reviewed publication byte remain fixed.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import urllib.error
import urllib.request

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BASE = "3dac6f5d1376b76c1bbabd500161e84c55743a29"
MANIFEST_SHA = "1ab2072067a08757974496566de959a704002e42fc907d0db8f58befb5dadd84"
CANDIDATE_SHA = "8c6d424a4e5957bdbd8bc0394c68afc1ad279692be58cfd0b77c61b9e8107132"
DIFF_REVIEW_SHA = "bb59a9877494065c0fff08dff5d208c5934edba9432238df50f938e21e2e44be"
ALLOWED = {
    "blueprint/frozen_layout.json", "blueprint/index.html",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/atomic/catalogue.json", "blueprint/milestones.json",
    "blueprint/dependency_graph.svg",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def need(value, message):
    if not value:
        raise RuntimeError(message)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None


def upload(raw, expected, token):
    # The only remote mutation in this program is this fixed Git-blob endpoint.
    payload = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode("utf-8")
    request = urllib.request.Request(
        "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs",
        data=payload, method="POST", headers={
            "Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
        })
    opener = urllib.request.build_opener(NoRedirect())
    for attempt in range(2):
        try:
            with opener.open(request, timeout=60) as response:
                result = json.loads(response.read(1024 * 1024))
            need(result.get("sha") == expected, "GitHub returned a different content-addressed blob")
            return result["sha"]
        except urllib.error.HTTPError as error:
            if error.code in (429, 500, 502, 503, 504) and attempt == 0:
                time.sleep(2)
                continue
            raise RuntimeError("GitHub blob upload HTTP " + str(error.code)) from None
        except (urllib.error.URLError, TimeoutError):
            if attempt == 0:
                time.sleep(2)
                continue
            raise RuntimeError("GitHub blob upload network failure") from None
    raise RuntimeError("No upload result")


def main():
    directory = Path(__file__).resolve().parent
    repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "collared-area-blueprint-blobs-63e3" / "receipt.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    result = {
        "schema": "reviewed-blueprint-unreferenced-blob-upload/v1",
        "status": "incomplete", "acceptance": "none; transport of already reviewed bytes only",
        "active_ref_writes": False, "commit_creates": False,
        "lean_or_lake_executed": False, "repository": REPOSITORY,
        "source_base": BASE, "candidate_manifest_sha256": CANDIDATE_SHA,
        "diff_review_sha256": DIFF_REVIEW_SHA,
        "uploader_sha256": sha(Path(__file__).read_bytes()),
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "uploaded": {},
    }
    try:
        need(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "Repository changed")
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
        need(head == os.environ["UPLOAD_HEAD_SHA"], "Uploader checkout is not the exact PR head")
        result["upload_source"] = head
        subprocess.run(["git", "merge-base", "--is-ancestor", BASE, head], cwd=repo, check=True)
        need(not subprocess.check_output(["git", "status", "--porcelain"], cwd=repo), "Initial checkout is not clean")
        manifest_bytes = (directory / "manifest.json").read_bytes()
        need(sha(manifest_bytes) == MANIFEST_SHA, "Reviewed manifest changed")
        manifest = json.loads(manifest_bytes)
        need(manifest["schema"] == "reviewed-blueprint-binary-patch-blob-upload/v1", "Manifest schema changed")
        need(manifest["repository"] == REPOSITORY and manifest["source_base"] == BASE, "Manifest provenance changed")
        need(manifest["candidate_manifest_sha256"] == CANDIDATE_SHA and manifest["diff_review_sha256"] == DIFF_REVIEW_SHA, "Independent review bindings changed")
        need(set(manifest["files"]) == ALLOWED, "Upload scope changed")
        patch = directory / "reviewed.patch"
        patch_bytes = patch.read_bytes()
        need(len(patch_bytes) == manifest["patch_bytes"] and sha(patch_bytes) == manifest["patch_sha256"], "Reviewed patch changed")
        result["manifest_sha256"] = MANIFEST_SHA
        result["patch_sha256"] = sha(patch_bytes)
        for name, info in manifest["files"].items():
            path = repo / name
            need(path.is_file() and not path.is_symlink(), "Unexpected source file kind")
            need(info["base_mode"] == "100644" and git_blob(path.read_bytes()) == info["base_git_blob"], "Reviewed base file changed: " + name)
        stats = subprocess.check_output(["git", "apply", "--numstat", "-z", str(patch)], cwd=repo).decode("utf-8").split("\0")
        names = [row.split("\t", 2)[2] for row in stats if row]
        need(len(names) == 6 and set(names) == ALLOWED, "Patch changes an unreviewed path")
        subprocess.run(["git", "apply", "--check", "--binary", str(patch)], cwd=repo, check=True)
        subprocess.run(["git", "apply", "--binary", str(patch)], cwd=repo, check=True)
        changed = subprocess.check_output(["git", "diff", "--name-only", "-z"], cwd=repo).decode("utf-8").split("\0")
        need({name for name in changed if name} == ALLOWED, "Unexpected working-tree change")
        prepared = {}
        for name, info in manifest["files"].items():
            raw = (repo / name).read_bytes()
            need(len(raw) == info["bytes"] and sha(raw) == info["sha256"], "Reconstructed file differs: " + name)
            need(git_blob(raw) == info["expected_git_blob"], "Reconstructed Git object differs: " + name)
            prepared[name] = raw
        # Verify all six reconstructed files before the first remote write.
        token = os.environ["GH_TOKEN"]
        need(bool(token), "No GitHub token")
        for name in sorted(ALLOWED):
            info = manifest["files"][name]
            actual = upload(prepared[name], info["expected_git_blob"], token)
            result["uploaded"][name] = {"git_blob": actual, "bytes": len(prepared[name]), "sha256": sha(prepared[name])}
            print("REVIEWED_BLUEPRINT_BLOB_UPLOADED " + json.dumps({"path": name, **result["uploaded"][name]}, sort_keys=True), flush=True)
        result["status"] = "reviewed-blob-upload-passed"
    except Exception as error:
        result["error_type"] = type(error).__name__
        raise
    finally:
        output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print("REVIEWED_BLUEPRINT_BLOB_UPLOAD_RESULT " + json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
