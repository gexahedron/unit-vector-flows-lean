#!/usr/bin/env python3
"""Publish only independently reviewed blueprint bytes on one temporary branch."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/native-blueprint-materialize-440d-v1"
PACKET_PATH = "docs/validation/continuation-native-continuity-440d/blueprint-materialization/packet.json"
HELPER_PATH = "docs/validation/continuation-native-continuity-440d/blueprint-materialization/materialize.py"
WORKFLOW_PATH = ".github/workflows/native-blueprint-materialize-440d.yml"
PACKET_GIT_BLOB = "25be454bdda413a52bbd3050f0a92fc3177087b5"
PACKET_SHA256 = "9c17b67dc7ec2ba92671b83c6ed6bf949501e17abc52f9d35f60a159695bb944"
EXPECTED_PATHS = frozenset({
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
})
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def run(*args: str) -> str:
    result = subprocess.run(args, check=False, text=True, capture_output=True)
    require(result.returncode == 0, "Command failed: " + args[0])
    return result.stdout.strip()


def git(*args: str) -> str:
    return run("git", *args)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    header = b"blob " + str(len(data)).encode("ascii") + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate packet key")
        result[key] = value
    return result


def regular_file(relative: str) -> Path:
    path = Path(relative)
    require(not path.is_absolute() and ".." not in path.parts, "Unsafe path")
    for parent in path.parents:
        require(not parent.is_symlink(), "Symlink parent")
    require(stat.S_ISREG(path.lstat().st_mode), "Expected a regular file")
    require(git("ls-files", "-s", "--", relative).startswith("100644 "), "Unexpected Git file mode")
    return path


def main() -> None:
    require(os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Wrong event")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("JAIN_BP_HEAD_REPOSITORY") == REPOSITORY, "Fork source refused")
    require(os.environ.get("JAIN_BP_HEAD_BRANCH") == BRANCH, "Wrong branch")
    require(git("config", "--get", "remote.origin.url") in (
        "https://github.com/" + REPOSITORY,
        "https://github.com/" + REPOSITORY + ".git",
    ), "Unexpected origin repository")
    require(git("remote", "get-url", "--push", "origin") in (
        "https://github.com/" + REPOSITORY,
        "https://github.com/" + REPOSITORY + ".git",
    ), "Unexpected push repository")
    expected_head = os.environ.get("JAIN_BP_EVENT_HEAD", "")
    require(bool(HEX40.fullmatch(expected_head)), "Invalid event head")
    require(git("rev-parse", "HEAD") == expected_head, "Checkout is not event head")
    require(not git("status", "--porcelain=v1", "--untracked-files=all"), "Checkout is not clean")
    require(bool(HEX40.fullmatch(PACKET_GIT_BLOB)) and bool(HEX64.fullmatch(PACKET_SHA256)), "Unfilled packet pins")
    raw = regular_file(PACKET_PATH).read_bytes()
    require(len(raw) <= 100000, "Packet exceeds reviewed bound")
    require(git_blob(raw) == PACKET_GIT_BLOB and sha256(raw) == PACKET_SHA256, "Packet identity mismatch")
    packet = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    require(packet["schema"] == "jain-440d-exact-blueprint-byte-splices/v1", "Wrong packet schema")
    base = packet["base"]
    require(isinstance(base, str) and bool(HEX40.fullmatch(base)), "Invalid base")
    require(git("rev-list", "--parents", "-n", "1", expected_head).split() == [expected_head, base], "Unexpected preparation ancestry")
    expected_additions = sorted("A\t" + p for p in (PACKET_PATH, HELPER_PATH, WORKFLOW_PATH))
    require(sorted(git("diff", "--name-status", base, expected_head).splitlines()) == expected_additions, "Preparation changes more than the three reviewed additions")
    files = packet["files"]
    require(isinstance(files, list) and len(files) == len(EXPECTED_PATHS), "Wrong file count")
    require({f["path"] for f in files} == EXPECTED_PATHS, "Wrong file set")
    outputs = []
    for entry in files:
        relative = entry["path"]
        require(entry["changed"] is True, "Unchanged file in publication scope")
        path = regular_file(relative)
        before = path.read_bytes()
        require(git("rev-parse", base + ":" + relative) == entry["beforeGitBlob"], "Base blob mismatch")
        require(git("rev-parse", expected_head + ":" + relative) == entry["beforeGitBlob"], "Head blob mismatch")
        require(len(before) == entry["beforeBytes"] and sha256(before) == entry["beforeSha256"] and git_blob(before) == entry["beforeGitBlob"], "Before bytes mismatch")
        original_utf16 = before.decode("utf-8").encode("utf-16-le")
        cursor = 0
        fragments = []
        edits = sorted(entry["edits"], key=lambda edit: edit["startUtf16"])
        for edit in edits:
            require(type(edit["startUtf16"]) is int and type(edit["endUtf16"]) is int, "Nonintegral splice")
            start, end = 2 * edit["startUtf16"], 2 * edit["endUtf16"]
            require(cursor <= start <= end <= len(original_utf16), "Invalid splice interval")
            old = original_utf16[start:end].decode("utf-16-le").encode("utf-8")
            require(sha256(old) == edit["beforeSha256"], "Splice preimage mismatch")
            fragments.extend((original_utf16[cursor:start], edit["replacement"].encode("utf-16-le")))
            cursor = end
        fragments.append(original_utf16[cursor:])
        after = b"".join(fragments).decode("utf-16-le").encode("utf-8")
        require(len(after) == entry["bytes"] and sha256(after) == entry["sha256"] and git_blob(after) == entry["gitBlob"], "After bytes mismatch")
        outputs.append((relative, path, after, entry))
    # All preimages, intervals and outputs are checked before any file write.
    for relative, path, after, entry in outputs:
        path.write_bytes(after)
    paths = sorted(EXPECTED_PATHS)
    git("add", "--", *paths)
    expected_modified = sorted("M\t" + p for p in paths)
    require(sorted(git("diff", "--cached", "--name-status", expected_head).splitlines()) == expected_modified, "Staged scope mismatch")
    require(not git("diff", "--name-only"), "Unstaged modifications")
    require(sorted(git("status", "--porcelain=v1", "--untracked-files=all").splitlines()) == sorted("M  " + p for p in paths), "Unexpected working tree state")
    git("-c", "user.name=github-actions[bot]", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit", "-m", "Materialize reviewed native-continuity supporting evidence")
    child = git("rev-parse", "HEAD")
    require(git("rev-list", "--parents", "-n", "1", child).split() == [child, expected_head], "Publication is not a direct child")
    require(sorted(git("diff", "--name-status", expected_head, child).splitlines()) == expected_modified, "Commit scope mismatch")
    for relative, path, after, entry in outputs:
        require(git("rev-parse", child + ":" + relative) == entry["gitBlob"], "Committed output mismatch")
    remote_ref = "refs/heads/" + BRANCH
    require(git("ls-remote", "--exit-code", "origin", remote_ref).split() == [expected_head, remote_ref], "Owned remote branch moved")
    # The child/parent checks make this a fast-forward. The explicit lease also
    # refuses any concurrent movement of this one temporary owned branch.
    git("push", "--force-with-lease=" + remote_ref + ":" + expected_head, "origin", child + ":" + remote_ref)
    require(git("ls-remote", "--exit-code", "origin", remote_ref).split() == [child, remote_ref], "Published ref verification failed")
    print(json.dumps({"status": "reviewed-blobs-published", "base": base, "prepared_head": expected_head, "published_commit": child, "branch": BRANCH, "files": [{"path": relative, "blob": entry["gitBlob"], "sha256": entry["sha256"], "bytes": entry["bytes"]} for relative, path, after, entry in outputs]}, sort_keys=True))


if __name__ == "__main__":
    main()
