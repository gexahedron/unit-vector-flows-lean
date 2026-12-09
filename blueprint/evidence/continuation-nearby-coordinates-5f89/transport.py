#!/usr/bin/env python3
"""Draft transport for the exact original nearby-coordinate evidence.

No proof acceptance is granted here. Stage after the full producer and the
independent receiver succeed; review the resulting inventory before publishing.
The immutable binding must contain actual, externally reviewed values. No value
is inferred from the current branch or selected from a latest-artifact query.

Only `publish` performs remote operations. It requires an already existing,
fixed owned evidence branch at the exact bound parent, reruns the receiver,
creates one additions-only commit, and uses an atomic explicit branch lease.
The new commit's sole parent is checked before pushing, so the leased update
can only be a one-commit fast-forward. There is no retry or main-branch write.
Git credentials for the fixed HTTPS remote must already be configured.

This draft has not been run, and its actual release binding remains uncreated.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REMOTE = "https://github.com/" + REPOSITORY + ".git"
BRANCH = "codex/continuation-nearby-evidence-20261209-5f89"
REF = "refs/heads/" + BRANCH
PREFIX = "blueprint/evidence/continuation-nearby-coordinates-5f89"
WORKFLOW = ".github/workflows/continuation-nearby-check-5f89.yml"
SCRIPT = "tools/lean/publish_continuation_nearby_5f89.py"
RECEIVER = "tools/lean/verify_continuation_nearby_5f89.py"
SCHEMA = "continuation-nearby-original-evidence-publication-5f89/v1"
PART_BYTES = 128 * 1024
MAX_ARCHIVE = 512 * 1024**2
MAX_INVENTORY = 2 * 1024**2
SMALL_FILES = {"binding.json", "artifact-provider.json", "producer-run.json",
               "verification.json", "receiver.py", "transport.py"}
COMMIT = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=unique_pairs)


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def read(path, limit):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= limit,
            "Missing, linked, empty, or oversized input: " + str(path))
    data = path.read_bytes()
    require(len(data) <= limit, "Input grew while read")
    return data


def git(repo, *arguments, data=None, env=None):
    if env is None:
        env = dict(os.environ)
        for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
                     "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_INDEX_FILE"):
            env.pop(name, None)
    return subprocess.check_output(["git", "-C", str(repo), *arguments], input=data, env=env)


def binding(raw, pinned):
    require(isinstance(pinned, str) and DIGEST.fullmatch(pinned) and sha(raw) == pinned,
            "Publication binding SHA256 differs")
    value = decode(raw)
    expected = {"schema", "repository", "branch", "workflow", "source_commit",
                "verifier_commit", "publisher_commit", "parent_commit", "run_id", "attempt",
                "artifact_id", "archive_bytes", "archive_sha256", "provider_sha256", "run_sha256",
                "verification_sha256", "verifier_sha256", "publisher_sha256"}
    require(isinstance(value, dict) and set(value) == expected, "Binding fields differ")
    require(value["schema"] == SCHEMA and value["repository"] == REPOSITORY
            and value["branch"] == BRANCH and value["workflow"] == WORKFLOW,
            "Binding repository, branch, or full workflow differs")
    for name in ("source_commit", "verifier_commit", "publisher_commit", "parent_commit"):
        require(isinstance(value[name], str) and COMMIT.fullmatch(value[name]), "Invalid " + name)
    for name in expected:
        if name.endswith("_sha256"):
            require(isinstance(value[name], str) and DIGEST.fullmatch(value[name]), "Invalid " + name)
    for name in ("run_id", "attempt", "artifact_id", "archive_bytes"):
        require(type(value[name]) is int and value[name] > 0, "Invalid " + name)
    require(value["archive_bytes"] <= MAX_ARCHIVE, "Original provider archive exceeds bound")
    return value


def git_source(repo, commit, name, digest):
    require(git(repo, "cat-file", "-t", commit).strip() == b"commit", "Missing exact source commit")
    raw = git(repo, "cat-file", "blob", commit + ":" + name)
    require(0 < len(raw) <= PART_BYTES and sha(raw) == digest, "Pinned Git source differs: " + name)
    return raw


def readme(value, binding_hash, inventory_hash):
    return ("# Replay the original continuation nearby-coordinate evidence\n\n"
        "This packet preserves the complete original provider ZIP, without repacking it. "
        "Its transport inventory does not establish mathematical acceptance. "
        "The existing receiver checks the full producer, all 19 strict roots, original dependency "
        "receipts, and the complete audit; original-contract review remains separate.\n\n"
        f"Source: `{value['source_commit']}`. Full producer run: `{value['run_id']}`, "
        f"attempt `{value['attempt']}`. Artifact: `{value['artifact_id']}`. "
        f"Original ZIP: `{value['archive_bytes']}` bytes, SHA256 `{value['archive_sha256']}`.\n\n"
        f"Receiver source commit: `{value['verifier_commit']}`. "
        f"Transport source commit: `{value['publisher_commit']}`.\n\n"
        "Use Python 3.11 or newer and a Git checkout containing the exact source commit and its "
        "referenced historical source objects, plus the receiver and transport source commits above. "
        "No Lean installation is needed for evidence replay. "
        "Set PACKET and PROOF_CHECKOUT to absolute paths, and REPORT to an unused path outside "
        "the packet. The command reconstructs original bytes in temporary storage and invokes "
        "the pinned, unchanged receiver. It also checks that the new report agrees with the "
        "preserved report. Allow space for the original ZIP and the receiver's bounded extraction.\n\n"
        "```sh\n"
        'python3 "$PACKET/transport.py" replay --packet "$PACKET" --repo "$PROOF_CHECKOUT" \\\n'
        f"  --binding-sha256 {binding_hash} \\\n"
        f"  --inventory-sha256 {inventory_hash} --output \"$REPORT\"\n"
        "```\n\n"
        "Metadata bytes are the independently retrieved GitHub provider/run records. "
        "The stored verification report is a prior result, not a substitute for replay. "
        "ZIP parts are ordered by the checked inventory and have exact 128 KiB boundaries, "
        "except the final part. Publication adds only this directory on the fixed owned evidence "
        "branch; it does not change sources, audit code, manuscript, or blueprint status.\n").encode()


def inspect_packet(packet, binding_hash, inventory_hash):
    require(packet.is_dir() and not packet.is_symlink(), "Packet must be a regular directory")
    manifest_raw = read(packet / "packet-inventory.json", MAX_INVENTORY)
    require(DIGEST.fullmatch(inventory_hash) and sha(manifest_raw) == inventory_hash,
            "Reviewed packet inventory differs")
    manifest = decode(manifest_raw)
    require(set(manifest) == {"schema", "scope", "binding_sha256", "archive_parts", "files"}
            and manifest["schema"] == SCHEMA and manifest["scope"] == "transport-only-no-proof-acceptance"
            and manifest["binding_sha256"] == binding_hash, "Inventory schema or binding differs")
    value = binding(read(packet / "binding.json", PART_BYTES), binding_hash)
    count = (value["archive_bytes"] + PART_BYTES - 1) // PART_BYTES
    parts = [f"raw/provider.zip.part-{index:05d}" for index in range(count)]
    require(manifest["archive_parts"] == parts and set(manifest["files"]) == SMALL_FILES | set(parts),
            "Exact original-byte part order or file scope differs")
    expected_files = set(manifest["files"]) | {"packet-inventory.json", "REPLAY.md"}
    actual_files = set()
    for path in packet.rglob("*"):
        require(not path.is_symlink(), "Packet contains a symbolic link")
        if path.is_dir():
            require(path.relative_to(packet).as_posix() == "raw", "Unexpected packet directory")
        else:
            require(path.is_file(), "Packet contains a nonregular entry")
            actual_files.add(path.relative_to(packet).as_posix())
    require(actual_files == expected_files, "Packet has missing or extra files")
    for name, row in manifest["files"].items():
        raw = read(packet / name, PART_BYTES)
        require(row == {"bytes": len(raw), "sha256": sha(raw)}, "Stored bytes differ: " + name)
    expected_small = {"artifact-provider.json": value["provider_sha256"],
        "producer-run.json": value["run_sha256"], "verification.json": value["verification_sha256"],
        "receiver.py": value["verifier_sha256"], "transport.py": value["publisher_sha256"],
        "binding.json": binding_hash}
    require(all(manifest["files"][name]["sha256"] == digest for name, digest in expected_small.items()),
            "Preserved metadata, receiver, or transport differs from binding")
    require(read(packet / "REPLAY.md", PART_BYTES) == readme(value, binding_hash, inventory_hash),
            "Replay instructions differ from the bound packet")
    for index, name in enumerate(parts):
        expected = min(PART_BYTES, value["archive_bytes"] - index * PART_BYTES)
        require(manifest["files"][name]["bytes"] == expected, "Original ZIP part boundary differs")
    return value, manifest, expected_files


def replay(packet, repo, binding_hash, inventory_hash, output):
    require(not output.exists() and not output.is_symlink()
            and not output.resolve().is_relative_to(packet.resolve()), "Replay output must be new and outside packet")
    value, manifest, _ = inspect_packet(packet, binding_hash, inventory_hash)
    require(sha(read(Path(__file__), PART_BYTES)) == value["publisher_sha256"], "Running transport differs")
    require(git_source(repo, value["publisher_commit"], SCRIPT, value["publisher_sha256"])
            == read(packet / "transport.py", PART_BYTES), "Transport differs from reviewed Git source")
    receiver = git_source(repo, value["verifier_commit"], RECEIVER, value["verifier_sha256"])
    require(receiver == read(packet / "receiver.py", PART_BYTES), "Receiver differs from reviewed Git source")
    with tempfile.TemporaryDirectory(prefix="nearby-original-replay-") as temporary:
        work = Path(temporary)
        archive, report = work / "provider-original.zip", work / "verification.json"
        originals = {}
        for name in ("artifact-provider.json", "producer-run.json", "verification.json"):
            raw = read(packet / name, PART_BYTES)
            require(sha(raw) == manifest["files"][name]["sha256"], "Replay input changed: " + name)
            originals[name] = raw
        for name, raw in {"receiver.py": receiver, "artifact-provider.json": originals["artifact-provider.json"],
                          "producer-run.json": originals["producer-run.json"]}.items():
            with (work / name).open("xb") as stream:
                stream.write(raw)
        digest, copied = hashlib.sha256(), 0
        with archive.open("xb") as outgoing:
            for name in manifest["archive_parts"]:
                raw = read(packet / name, PART_BYTES)
                require(sha(raw) == manifest["files"][name]["sha256"], "ZIP part changed during replay")
                outgoing.write(raw)
                digest.update(raw)
                copied += len(raw)
        require(copied == value["archive_bytes"] and digest.hexdigest() == value["archive_sha256"],
                "Reassembled bytes are not the original provider ZIP")
        command = [sys.executable, "-I", str(work / "receiver.py"), "verify", "--repo", str(repo),
            "--archive", str(archive), "--artifact-provider", str(work / "artifact-provider.json"),
            "--producer-run", str(work / "producer-run.json"), "--artifact-id", str(value["artifact_id"]),
            "--run-id", str(value["run_id"]), "--attempt", str(value["attempt"]),
            "--expected-head", value["source_commit"], "--work-dir", str(work), "--output", str(report)]
        with (work / "receiver.log").open("xb") as log:
            result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        require(result.returncode == 0, "Existing receiver rejected original evidence; no publication is permitted")
        actual = read(report, PART_BYTES)
        require(decode(actual) == decode(originals["verification.json"]),
                "Fresh receiver result differs from preserved original result")
        inspect_packet(packet, binding_hash, inventory_hash)
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("xb") as saved:
            saved.write(actual)
    return value


def stage(args):
    raw_binding = read(args.binding, PART_BYTES)
    value = binding(raw_binding, args.binding_sha256)
    require(not args.output.exists() and not args.output.is_symlink(), "Packet output must be new")
    require(args.archive.is_file() and not args.archive.is_symlink()
            and args.archive.stat().st_size == value["archive_bytes"], "Original ZIP size or file kind differs")
    small = {"binding.json": raw_binding,
        "artifact-provider.json": read(args.artifact_provider, PART_BYTES),
        "producer-run.json": read(args.producer_run, PART_BYTES),
        "verification.json": read(args.verification, PART_BYTES),
        "receiver.py": git_source(args.repo, value["verifier_commit"], RECEIVER, value["verifier_sha256"]),
        "transport.py": git_source(args.repo, value["publisher_commit"], SCRIPT, value["publisher_sha256"])}
    require(sha(read(Path(__file__), PART_BYTES)) == value["publisher_sha256"], "Running publisher differs")
    args.output.mkdir(parents=True)
    (args.output / "raw").mkdir()
    files, parts = {}, []
    def store(name, raw):
        require(0 < len(raw) <= PART_BYTES, "Stored file exceeds part bound")
        with (args.output / name).open("xb") as stream:
            stream.write(raw)
        files[name] = {"bytes": len(raw), "sha256": sha(raw)}
    for name, raw in sorted(small.items()):
        store(name, raw)
    digest, size = hashlib.sha256(), 0
    with args.archive.open("rb") as incoming:
        while raw := incoming.read(PART_BYTES):
            require(size + len(raw) <= value["archive_bytes"], "Original ZIP grew during staging")
            name = f"raw/provider.zip.part-{len(parts):05d}"
            store(name, raw)
            parts.append(name)
            digest.update(raw)
            size += len(raw)
    require(size == value["archive_bytes"] and digest.hexdigest() == value["archive_sha256"],
            "Original ZIP digest differs; staged directory is incomplete and must not be published")
    manifest = encode({"schema": SCHEMA, "scope": "transport-only-no-proof-acceptance",
        "binding_sha256": args.binding_sha256, "archive_parts": parts, "files": files})
    require(len(manifest) <= MAX_INVENTORY, "Publication inventory exceeds bound")
    with (args.output / "packet-inventory.json").open("xb") as stream:
        stream.write(manifest)
    inventory_hash = sha(manifest)
    with (args.output / "REPLAY.md").open("xb") as stream:
        stream.write(readme(value, args.binding_sha256, inventory_hash))
    with tempfile.TemporaryDirectory(prefix="nearby-stage-receiver-") as temporary:
        replay(args.output, args.repo, args.binding_sha256, inventory_hash, Path(temporary) / "report.json")
    print(json.dumps({"scope": "transport-only-no-proof-acceptance", "remote_writes": False,
        "packet": str(args.output), "inventory_sha256": inventory_hash, "archive_parts": len(parts)}, sort_keys=True))


def publish(args):
    value, manifest, expected_files = inspect_packet(args.packet, args.binding_sha256, args.inventory_sha256)
    require(not args.output.exists() and not args.output.is_symlink()
            and not args.output.resolve().is_relative_to(args.packet.resolve()),
            "Publication receipt must be new and outside packet")
    require(sha(read(Path(__file__), PART_BYTES)) == value["publisher_sha256"], "Running publisher differs")
    git_source(args.repo, value["publisher_commit"], SCRIPT, value["publisher_sha256"])
    require(git(args.repo, "rev-parse", "HEAD").decode().strip() == value["publisher_commit"],
            "Controller checkout is not the bound publisher commit")
    git(args.repo, "diff", "--quiet")
    git(args.repo, "diff", "--cached", "--quiet")
    with tempfile.TemporaryDirectory(prefix="nearby-evidence-publication-") as temporary:
        work = Path(temporary)
        replay(args.packet, args.repo, args.binding_sha256, args.inventory_sha256, work / "replay.json")
        bare = work / "git"
        bare.mkdir()
        git(bare, "init", "--bare", "--quiet", "--template=")
        git(bare, "config", "http.followRedirects", "false")
        git(bare, "remote", "add", "origin", REMOTE)
        env = dict(os.environ, GIT_INDEX_FILE=str(work / "index"), GIT_TERMINAL_PROMPT="0")
        for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
                     "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            env.pop(name, None)
        def exact_remote(expected):
            actual = git(bare, "ls-remote", "--heads", "origin", REF, env=env)
            require(actual == (expected + "\t" + REF + "\n").encode(), "Owned evidence branch lease changed")
        exact_remote(value["parent_commit"])
        git(bare, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", REF, env=env)
        require(git(bare, "rev-parse", "FETCH_HEAD", env=env).decode().strip() == value["parent_commit"],
                "Fetched parent differs from explicit lease")
        require(not git(bare, "ls-tree", value["parent_commit"], "--", PREFIX, env=env),
                "Evidence directory already exists; refusing replacement")
        git(bare, "read-tree", value["parent_commit"], env=env)
        entries, expected_blobs = [], {}
        for name in sorted(expected_files):
            limit = MAX_INVENTORY if name == "packet-inventory.json" else PART_BYTES
            raw = read(args.packet / name, limit)
            if name == "packet-inventory.json":
                require(sha(raw) == args.inventory_sha256, "Reviewed inventory changed during Git staging")
            elif name == "REPLAY.md":
                require(raw == readme(value, args.binding_sha256, args.inventory_sha256),
                        "Replay instructions changed during Git staging")
            else:
                require(manifest["files"][name] == {"bytes": len(raw), "sha256": sha(raw)},
                        "Reviewed file changed during Git staging: " + name)
            blob = git(bare, "hash-object", "-w", "--stdin", data=raw, env=env).decode().strip()
            require(blob == hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\x00" + raw).hexdigest(),
                    "Git stored a different publication blob")
            path = PREFIX + "/" + name
            expected_blobs[path] = blob
            entries.append(("100644 " + blob + "\t" + path).encode() + b"\x00")
        inspect_packet(args.packet, args.binding_sha256, args.inventory_sha256)
        git(bare, "update-index", "-z", "--index-info", data=b"".join(entries), env=env)
        tree = git(bare, "write-tree", env=env).decode().strip()
        message = ("Preserve exact original continuation nearby-coordinate evidence\n\n"
            f"Binding SHA256: {args.binding_sha256}\nInventory SHA256: {args.inventory_sha256}\n"
            f"Original producer: {value['source_commit']} / {value['run_id']} / {value['attempt']}\n"
            f"Original artifact: {value['artifact_id']} / {value['archive_sha256']}\n"
            "Transport only; no source, manuscript, audit, or blueprint status change.\n")
        commit = git(bare, "-c", "user.name=github-actions[bot]", "-c",
            "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit-tree", tree,
            "-p", value["parent_commit"], data=message.encode(), env=env).decode().strip()
        headers = git(bare, "cat-file", "commit", commit, env=env).split(b"\n\n", 1)[0].splitlines()
        require([line for line in headers if line.startswith(b"parent ")]
                == [("parent " + value["parent_commit"]).encode()], "New commit does not have exactly the leased parent")
        changes = git(bare, "diff-tree", "--no-commit-id", "--name-status", "-r", "-z",
                      value["parent_commit"], commit, env=env).split(b"\x00")
        require(changes[-1] == b"" and len(changes) == 2 * len(expected_blobs) + 1
                and all(status == b"A" for status in changes[:-1:2])
                and {path.decode() for path in changes[1:-1:2]} == set(expected_blobs),
                "Publication is not exactly the reviewed additions-only path set")
        actual_blobs = {}
        for entry in git(bare, "ls-tree", "-r", "-z", commit, "--", PREFIX, env=env).split(b"\x00"):
            if entry:
                info, name = entry.split(b"\t", 1)
                mode, kind, oid = info.split()
                require(mode == b"100644" and kind == b"blob", "Publication contains a nonregular Git entry")
                actual_blobs[name.decode()] = oid.decode()
        require(actual_blobs == expected_blobs, "Committed publication tree differs from reviewed bytes")
        exact_remote(value["parent_commit"])
        git(bare, "push", "--porcelain", "--force-with-lease=" + REF + ":" + value["parent_commit"],
            "origin", commit + ":" + REF, env=env)
        exact_remote(commit)
        receipt = {"schema": SCHEMA, "scope": "transport-only-no-proof-acceptance", "published": True,
            "repository": REPOSITORY, "branch": BRANCH, "parent": value["parent_commit"],
            "commit": commit, "tree": tree, "binding_sha256": args.binding_sha256,
            "inventory_sha256": args.inventory_sha256, "source_commit": value["source_commit"],
            "run_id": value["run_id"], "attempt": value["attempt"], "artifact_id": value["artifact_id"],
            "original_zip_sha256": value["archive_sha256"], "git_blobs": expected_blobs,
            "remote_ref_roundtrip": True, "independent_public_readback_still_required": True}
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("xb") as stream:
            stream.write(encode(receipt))
        print(json.dumps({"published": True, "scope": receipt["scope"], "commit": commit,
                          "receipt": str(args.output)}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for name in ("stage", "replay", "publish"):
        command = modes.add_parser(name)
        command.add_argument("--repo", type=Path, required=True)
        command.add_argument("--binding-sha256", required=True)
        command.add_argument("--output", type=Path, required=True)
        if name == "stage":
            for option in ("binding", "archive", "artifact-provider", "producer-run", "verification"):
                command.add_argument("--" + option, type=Path, required=True)
        else:
            command.add_argument("--packet", type=Path, required=True)
            command.add_argument("--inventory-sha256", required=True)
    args = parser.parse_args()
    for name, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, name, value.absolute())
    if args.mode == "stage":
        stage(args)
    elif args.mode == "publish":
        publish(args)
    else:
        replay(args.packet, args.repo, args.binding_sha256, args.inventory_sha256, args.output)
        print(json.dumps({"replayed": True, "remote_writes": False, "report": str(args.output)}, sort_keys=True))


if __name__ == "__main__":
    main()
