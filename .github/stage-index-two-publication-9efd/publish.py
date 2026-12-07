#!/usr/bin/env python3
"""Publish one bounded, exact-byte reviewed snapshot to one pinned proof branch.

This is transport only: it never imports or executes payload files, builds the
project, changes acceptance criteria, merges a branch, or writes main. The plan
and payload must be committed together on the separate NEVER-MERGE helper branch.
Python 3.12 and Git are the only dependencies.
"""

from __future__ import annotations

import argparse
import base64
import binascii
import hashlib
import json
import lzma
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
TARGET_BRANCH = "codex/stage-index-two-breaking-20261207-9efd"
HELPER_BRANCH = "codex/stage-index-two-validation-20261207-9efd"
TARGET_REF = "refs/heads/" + TARGET_BRANCH
REMOTE_URLS = {
    "https://github.com/" + REPOSITORY,
    "https://github.com/" + REPOSITORY + ".git",
}
FIXED_PATHS = frozenset({
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
    "blueprint/coordination.md",
})
EVIDENCE_PREFIX = "blueprint/evidence/native-stage-index-two-breaking-9efd/"
MAX_BYTES = 30_000_000
MAX_PLAN_BYTES = 100_000
MAX_PART_BYTES = 90_000
MAX_PARTS = 512
MAX_FILES = 1_024
COMMIT_MESSAGE = "Finalize reviewed native stage index two breaking evidence\n"
HASH40 = re.compile(r"[0-9a-f]{40}\Z")
HASH64 = re.compile(r"[0-9a-f]{64}\Z")
SAFE_SEGMENT = re.compile(r"[A-Za-z0-9_.-]{1,255}\Z")


class Rejected(Exception):
    """A bounded validation or publication precondition was not met."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise Rejected(message)


def exact_keys(value: object, keys: set[str], label: str) -> dict:
    require(type(value) is dict, label + " must be a JSON object")
    require(set(value) == keys, label + " has missing or unexpected fields")
    return value


def bounded_int(value: object, low: int, high: int, label: str) -> int:
    require(type(value) is int and low <= value <= high, label + " is out of bounds")
    return value


def checked_hash(value: object, pattern: re.Pattern, label: str) -> str:
    require(type(value) is str and pattern.fullmatch(value) is not None,
            label + " must be a full lowercase hash")
    return value


def unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def parse_json(raw: bytes, label: str) -> object:
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_constant=lambda _: (_ for _ in ()).throw(
                              Rejected("nonfinite JSON number")))
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError) as exc:
        raise Rejected(label + " is not valid bounded UTF-8 JSON") from exc


def read_regular(path: Path, maximum: int) -> bytes:
    # O_NOFOLLOW prevents a final-component symlink from being read. Ancestors of
    # payload parts are the already-resolved, immutable transport directory.
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except OSError as exc:
        raise Rejected("cannot read required regular transport file") from exc
    try:
        info = os.fstat(descriptor)
        require(stat.S_ISREG(info.st_mode), "transport file is not regular")
        require(info.st_size <= maximum, "transport file exceeds bound")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            raw = stream.read(maximum + 1)
        require(len(raw) <= maximum and len(raw) == info.st_size,
                "transport file changed or exceeds bound")
        return raw
    finally:
        os.close(descriptor)


def validate_path(path: object) -> str:
    require(type(path) is str and len(path) <= 1_024, "invalid payload path")
    require(path in FIXED_PATHS or path.startswith(EVIDENCE_PREFIX),
            "payload path is outside the fixed publication scope")
    components = path.split("/")
    require(all(SAFE_SEGMENT.fullmatch(part) is not None and
                part not in {".", ".."} and part.lower() != ".git"
                for part in components), "unsafe payload path component")
    require(str(PurePosixPath(path)) == path, "noncanonical payload path")
    return path


def load_snapshot(plan_path: Path) -> tuple[dict, dict[str, bytes]]:
    require(not plan_path.is_symlink(), "plan cannot be a symlink")
    plan_path = plan_path.resolve(strict=True)
    plan = exact_keys(parse_json(read_regular(plan_path, MAX_PLAN_BYTES), "plan"), {
        "schema_version", "repository", "target_branch", "expected_parent",
        "expected_tree", "compressed_sha256", "compressed_bytes",
        "payload_json_bytes", "files_bytes", "file_count", "parts",
    }, "plan")
    require(type(plan["schema_version"]) is int and plan["schema_version"] == 1,
            "unsupported plan schema")
    require(plan["repository"] == REPOSITORY, "repository pin mismatch")
    require(plan["target_branch"] == TARGET_BRANCH, "target branch pin mismatch")
    checked_hash(plan["expected_parent"], HASH40, "expected parent")
    checked_hash(plan["expected_tree"], HASH40, "expected tree")
    checked_hash(plan["compressed_sha256"], HASH64, "compressed SHA256")
    bounded_int(plan["compressed_bytes"], 1, MAX_BYTES, "compressed bytes")
    bounded_int(plan["payload_json_bytes"], 1, MAX_BYTES, "payload JSON bytes")
    bounded_int(plan["files_bytes"], 0, MAX_BYTES, "decoded file bytes")
    bounded_int(plan["file_count"], 1, MAX_FILES, "file count")
    require(type(plan["parts"]) is list and 1 <= len(plan["parts"]) <= MAX_PARTS,
            "part count is out of bounds")
    encoded_parts = []
    encoded_total = 0
    for index, part in enumerate(plan["parts"]):
        part = exact_keys(part, {"path", "bytes", "sha256"}, "part")
        require(part["path"] == f"part-{index:04d}.b64", "part sequence mismatch")
        bounded_int(part["bytes"], 1, MAX_PART_BYTES, "part bytes")
        checked_hash(part["sha256"], HASH64, "part SHA256")
        raw = read_regular(plan_path.parent / part["path"], MAX_PART_BYTES)
        require(len(raw) == part["bytes"], "part length mismatch")
        require(hashlib.sha256(raw).hexdigest() == part["sha256"],
                "part SHA256 mismatch")
        encoded_total += len(raw)
        require(encoded_total <= 4 * ((MAX_BYTES + 2) // 3),
                "aggregate base64 exceeds bound")
        encoded_parts.append(raw)
    encoded = b"".join(encoded_parts)
    try:
        compressed = base64.b64decode(encoded, validate=True)
    except (ValueError, binascii.Error) as exc:
        raise Rejected("transport is not strict base64") from exc
    require(base64.b64encode(compressed) == encoded, "noncanonical transport base64")
    require(len(compressed) == plan["compressed_bytes"], "compressed size mismatch")
    require(hashlib.sha256(compressed).hexdigest() == plan["compressed_sha256"],
            "aggregate compressed SHA256 mismatch")
    try:
        decompressor = lzma.LZMADecompressor(format=lzma.FORMAT_XZ,
                                            memlimit=64 * 1024 * 1024)
        raw_payload = decompressor.decompress(
            compressed, max_length=plan["payload_json_bytes"] + 1)
        require(len(raw_payload) == plan["payload_json_bytes"],
                "decoded JSON size mismatch or limit exceeded")
        require(decompressor.eof and not decompressor.unused_data,
                "truncated, overlong, or concatenated compressed stream")
    except lzma.LZMAError as exc:
        raise Rejected("invalid or excessive-memory XZ stream") from exc
    payload = parse_json(raw_payload, "payload")
    require(type(payload) is dict and len(payload) == plan["file_count"],
            "payload must map exactly the planned number of paths")
    files = {}
    total = 0
    for path, item in payload.items():
        validate_path(path)
        item = exact_keys(item, {"mode", "bytes", "sha256", "git_blob", "base64"},
                          "payload file")
        require(item["mode"] == "100644", "only regular nonexecutable files allowed")
        bounded_int(item["bytes"], 0, MAX_BYTES, "file bytes")
        checked_hash(item["sha256"], HASH64, "file SHA256")
        checked_hash(item["git_blob"], HASH40, "Git blob")
        require(type(item["base64"]) is str, "file base64 must be a string")
        try:
            data = base64.b64decode(item["base64"], validate=True)
        except (ValueError, binascii.Error) as exc:
            raise Rejected("file content is not strict base64") from exc
        require(base64.b64encode(data).decode("ascii") == item["base64"],
                "noncanonical file base64")
        require(len(data) == item["bytes"], "file size mismatch")
        total += len(data)
        require(total <= MAX_BYTES, "aggregate decoded file limit exceeded")
        require(hashlib.sha256(data).hexdigest() == item["sha256"],
                "file SHA256 mismatch")
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") +
                                b"\0" + data).hexdigest()
        require(git_blob == item["git_blob"], "Git blob mismatch")
        files[path] = data
    require(total == plan["files_bytes"], "aggregate decoded file size mismatch")
    paths = set(files)
    require(not any(str(ancestor) in paths for path in paths
                    for ancestor in PurePosixPath(path).parents),
            "payload paths conflict as files and directories")
    return plan, files


def git_environment() -> dict[str, str]:
    # Do not inherit an alternate index, replacement object directory, injected
    # config, global hooks, prompting, or tracing. Actions checkout's credential
    # stays in the isolated checkout's local config; it is never read or logged.
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("GIT_")}
    env.update({
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_ATTR_NOSYSTEM": "1",
        "GIT_NO_REPLACE_OBJECTS": "1",
        "GIT_TERMINAL_PROMPT": "0",
        "GIT_AUTHOR_NAME": "github-actions[bot]",
        "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "github-actions[bot]",
        "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
        "LC_ALL": "C",
    })
    return env


def git(checkout: Path, *args: str, data: bytes | None = None,
        allowed: set[int] = frozenset({0}), network: bool = False) -> subprocess.CompletedProcess:
    env = git_environment()
    if network:
        env["GIT_ALLOW_PROTOCOL"] = "https"
    try:
        result = subprocess.run([
            "git", "--literal-pathspecs", "-c", "core.hooksPath=" + os.devnull,
            "-c", "core.fsmonitor=false", "-c", "core.autocrlf=false",
            "-c", "core.safecrlf=false", "-c", "core.fileMode=true",
            "-c", "commit.gpgsign=false", "-c", "push.gpgsign=false",
            "-C", str(checkout), *args,
        ], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=env, timeout=180 if network else 90, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise Rejected("Git operation failed or exceeded its time limit") from exc
    require(result.returncode in allowed,
            "Git operation rejected (exit " + str(result.returncode) +
            "); raw output withheld to avoid credential disclosure")
    return result


def git_text(checkout: Path, *args: str, **kwargs) -> str:
    return git(checkout, *args, **kwargs).stdout.decode("utf-8").strip()


def verify_checkout(checkout: Path, plan_path: Path, plan: dict) -> Path:
    require(not checkout.is_symlink(), "checkout cannot be a symlink")
    checkout = checkout.resolve(strict=True)
    require(not plan_path.resolve().is_relative_to(checkout),
            "transport must be outside the publication checkout")
    dotgit = checkout / ".git"
    require(dotgit.is_dir() and not dotgit.is_symlink(),
            "publication requires a separate clone with its own .git directory")
    require(Path(git_text(checkout, "rev-parse", "--show-toplevel")).resolve() == checkout,
            "checkout must be the repository root")
    for flag in ("--git-dir", "--git-common-dir"):
        location = Path(git_text(checkout, "rev-parse", flag))
        location = location if location.is_absolute() else checkout / location
        require(location.resolve() == dotgit, "shared Git metadata is not allowed")
    require(git_text(checkout, "rev-parse", "--show-object-format") == "sha1",
            "unexpected Git object format")
    require(git_text(checkout, "rev-parse", "HEAD") == plan["expected_parent"],
            "checkout HEAD differs from the pinned parent")
    require(git_text(checkout, "cat-file", "-t", plan["expected_parent"]) == "commit",
            "expected parent is not a commit")
    require(git(checkout, "symbolic-ref", "-q", "HEAD", allowed={0, 1}).returncode == 1,
            "publication checkout must have a detached HEAD")
    require(not git_text(checkout, "status", "--porcelain=v1", "--untracked-files=all",
                         "--ignored=matching"), "publication checkout is not clean")
    require(git_text(checkout, "rev-parse", "HEAD^{tree}") != plan["expected_tree"],
            "publication must change the parent tree")
    return checkout


def check_remote(checkout: Path, expected: str) -> None:
    for args in (("remote", "get-url", "--all", "origin"),
                 ("remote", "get-url", "--push", "--all", "origin")):
        require(git_text(checkout, *args) in REMOTE_URLS,
                "origin URL is not the pinned GitHub repository")
    response = git_text(checkout, "ls-remote", "--exit-code", "origin", TARGET_REF,
                        network=True)
    require(response == expected + "\t" + TARGET_REF,
            "remote proof branch does not have the expected commit")


def write_and_stage(checkout: Path, plan: dict, files: dict[str, bytes]) -> str:
    # Parse the parent tree before any write. In particular, neither a symlink
    # nor a submodule may be replaced or traversed by a payload file.
    parent_entries = {}
    for record in git(checkout, "ls-tree", "-r", "-z", plan["expected_parent"]).stdout.split(b"\0"):
        if record:
            metadata, raw_path = record.split(b"\t", 1)
            mode, kind, blob = metadata.decode("ascii").split(" ")
            parent_entries[raw_path.decode("utf-8")] = (mode, kind, blob)
    for path in sorted(files):
        if path in parent_entries:
            require(parent_entries[path][0:2] == ("100644", "blob"),
                    "payload would replace a nonregular or executable parent entry")
        for ancestor in PurePosixPath(path).parents:
            if str(ancestor) in parent_entries:
                raise Rejected("payload would traverse a parent file or submodule")
        target = checkout / path
        current = checkout
        for component in PurePosixPath(path).parts[:-1]:
            current = current / component
            if current.exists() or current.is_symlink():
                require(stat.S_ISDIR(current.lstat().st_mode),
                        "payload ancestor is not a real directory")
            else:
                current.mkdir(mode=0o755)
        if target.exists() or target.is_symlink():
            target_info = target.lstat()
            require(stat.S_ISREG(target_info.st_mode) and target_info.st_nlink == 1,
                    "payload target is not an unshared regular file")
        descriptor = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW,
                             0o644)
        try:
            opened_info = os.fstat(descriptor)
            require(stat.S_ISREG(opened_info.st_mode) and opened_info.st_nlink == 1,
                    "opened payload target is not an unshared regular file")
            os.ftruncate(descriptor, 0)
            os.fchmod(descriptor, 0o644)
            with os.fdopen(descriptor, "wb", closefd=False) as stream:
                stream.write(files[path])
                stream.flush()
        finally:
            os.close(descriptor)
        # hash-object --stdin and cacheinfo deliberately bypass clean filters,
        # attributes, and hooks. The Git index receives the reviewed raw bytes.
        blob = git_text(checkout, "hash-object", "-w", "--stdin", data=files[path])
        expected_blob = hashlib.sha1(b"blob " + str(len(files[path])).encode("ascii") +
                                    b"\0" + files[path]).hexdigest()
        require(blob == expected_blob, "Git stored different file bytes")
        git(checkout, "update-index", "--add", "--cacheinfo", "100644", blob, path)
    changes = git(checkout, "diff", "--cached", "--name-status", "--no-renames", "-z",
                  plan["expected_parent"], "--").stdout.split(b"\0")
    require(changes[-1] == b"" and (len(changes) - 1) % 2 == 0,
            "unexpected staged change format")
    changed_paths = set()
    for index in range(0, len(changes) - 1, 2):
        require(changes[index] in {b"A", b"M"}, "deletions or non-file changes forbidden")
        changed_paths.add(changes[index + 1].decode("utf-8"))
    require(changed_paths == set(files), "staged changes differ from exact payload paths")
    tree = git_text(checkout, "write-tree")
    require(tree == plan["expected_tree"], "complete Git tree differs from reviewed tree")
    for path, data in files.items():
        require(read_regular(checkout / path, MAX_BYTES) == data,
                "written working-tree file differs from reviewed bytes")
    return tree


def make_push_guard(directory: Path, parent: str, commit: str) -> None:
    # Git supplies the advertised old ref to pre-push. Requiring that exact value
    # closes the ls-remote/push race. Git's receive operation then uses that old
    # value atomically. The actual push contains neither force nor '+' refspecs.
    values = repr({"parent": parent, "commit": commit, "ref": TARGET_REF,
                   "urls": sorted(REMOTE_URLS)})
    source = """#!/usr/bin/env python3
import sys
EXPECTED = """ + values + """
lines = sys.stdin.read(1025).splitlines()
ok = (len(sys.argv) == 3 and sys.argv[1] == 'origin' and
      sys.argv[2] in EXPECTED['urls'] and len(lines) == 1)
if ok:
    fields = lines[0].split()
    ok = fields == [EXPECTED['commit'], EXPECTED['commit'],
                    EXPECTED['ref'], EXPECTED['parent']]
if not ok:
    print('Rejected: advertised proof-branch update differs from the pinned lease.',
          file=sys.stderr)
    sys.exit(1)
"""
    guard = directory / "pre-push"
    guard.write_text(source, encoding="utf-8")
    guard.chmod(0o755)


def require_publication_context() -> None:
    require(os.environ.get("GITHUB_ACTIONS") == "true", "publication requires GitHub Actions")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY,
            "Actions repository does not match pin")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "publication requires push event")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + HELPER_BRANCH,
            "Actions ref is not the isolated helper branch")
    checked_hash(os.environ.get("GITHUB_SHA"), HASH40, "transport commit")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inspect", "verify", "publish"))
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--checkout", type=Path)
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args()
    require(args.mode == "inspect" or args.checkout is not None,
            "verify/publish requires a separate checkout")
    require(args.mode == "inspect" or args.github_output is None,
            "GitHub output is only supported by inspect")
    plan, files = load_snapshot(args.plan)
    if args.mode == "inspect":
        if args.github_output:
            with args.github_output.open("a", encoding="ascii") as stream:
                stream.write("parent=" + plan["expected_parent"] + "\n")
                stream.write("tree=" + plan["expected_tree"] + "\n")
        print(json.dumps({"result": "snapshot-validated", "parent": plan["expected_parent"],
                          "tree": plan["expected_tree"], "files": len(files),
                          "decoded_bytes": plan["files_bytes"]}, sort_keys=True))
        return
    if args.mode == "publish":
        require_publication_context()
    checkout = verify_checkout(args.checkout, args.plan, plan)
    if args.mode == "publish":
        check_remote(checkout, plan["expected_parent"])
    tree = write_and_stage(checkout, plan, files)
    if args.mode == "verify":
        print(json.dumps({"result": "dry-run-tree-verified", "parent": plan["expected_parent"],
                          "tree": tree, "files": len(files), "push": False}, sort_keys=True))
        return
    commit = git_text(checkout, "commit-tree", tree, "-p", plan["expected_parent"],
                      data=COMMIT_MESSAGE.encode("utf-8"))
    checked_hash(commit, HASH40, "created commit")
    require(git_text(checkout, "show", "-s", "--format=%P", commit) == plan["expected_parent"],
            "created commit has an unexpected parent")
    require(git_text(checkout, "rev-parse", commit + "^{tree}") == tree,
            "created commit has an unexpected tree")
    print(json.dumps({"result": "commit-created", "parent": plan["expected_parent"],
                      "tree": tree, "commit": commit}, sort_keys=True), flush=True)
    check_remote(checkout, plan["expected_parent"])
    with tempfile.TemporaryDirectory(prefix="reviewed-publication-guard-") as temporary:
        guard_directory = Path(temporary)
        make_push_guard(guard_directory, plan["expected_parent"], commit)
        git(checkout, "-c", "core.hooksPath=" + str(guard_directory),
            "-c", "push.default=nothing", "-c", "push.followTags=false",
            "push", "--porcelain", "origin", commit + ":" + TARGET_REF, network=True)
    check_remote(checkout, commit)
    print(json.dumps({"result": "published", "repository": REPOSITORY,
                      "branch": TARGET_BRANCH, "parent": plan["expected_parent"],
                      "tree": tree, "commit": commit}, sort_keys=True), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, UnicodeError) as exc:
        # Do not dump commands, environment, credentials, payloads, or tracebacks.
        print("Publication rejected: " + (str(exc) if isinstance(exc, Rejected)
                                          else type(exc).__name__), file=sys.stderr)
        sys.exit(1)
