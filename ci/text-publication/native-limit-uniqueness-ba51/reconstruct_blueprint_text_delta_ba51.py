#!/usr/bin/env python3
"""Reconstruct exactly five approved UTF-8 blueprint files; no network or Git writes.

The host publisher may import validate_package and reconstruct_file. Every
reconstruction validates the hardcoded original and target byte identities.
The coordinating publisher must require EXPECTED_TARGET_TREE after overlaying
the complete 115-file prepared inventory, before changing any repository ref.
The optional CLI checks that already prepared tree without creating a tree.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

SCHEMA = "jain-ba51-approved-blueprint-utf8-delta-v1"
BASE_COMMIT = "2aa025536fa72dcfb520f676bd63e180e673e5e2"
BASE_TREE = "012ad119fb255fd049c0d2b9cb0a05f25e367465"
EXPECTED_TARGET_TREE = "521c2164b696da76f9e816f93feeba1c108fc052"
PREPARATION_SHA256 = "767e51243ebd5a6d496a31897d26462c5b86fea1ea6ddecbe7b4e78240053f7b"
# path: base Git blob, base SHA-256, base bytes, target Git blob, target SHA-256, target bytes
IDENTITIES = {
    "blueprint/atomic/catalogue.json": (
        "b2aa99f72cf454f220e407e5020e06341c23e9e7",
        "d554f73af1d30ba8ad1b4ad16850e7d286731435ff74d89b21a4ed5b018400d7", 3095048,
        "985189d210dfd0c40a108be9fc593b0c290500f7",
        "6c633f22ecf1c98c82fbea9727096a2ae13bdf986cd07b796922846dd9b5771a", 3109503),
    "blueprint/evidence/complete-source-audit.json": (
        "a2bd8b96dd2a14a5b784509c8aecfd43c317f31d",
        "d09881933166d3b5ad476986c98216803ec168d894c48711915578c33b26eb0b", 3990509,
        "3c331e5f159898a3a908ce4f3d201ef776d3532c",
        "0a9e7997395b9da8c1ff906a50dd79ff1c0c2fbb12a2e488088e17d4509da3ac", 4011127),
    "blueprint/dependency_graph.svg": (
        "656210f61a0aaeed5fa6951f74b5d499579de1ef",
        "49064c2dfc148187b6f40d3e640a7d712574e99e882a393d00fcd78bf9bcf2bd", 1783226,
        "c6a89bce0a543b6ee4e7582438eb96be94eb84c7",
        "0c4c4f18fde2c1049cd192bdda0185acdf93ff0dba610a2a4e7986025e3386c7", 1784752),
    "blueprint/index.html": (
        "a271ed315b47f9e113b855598cde421592935b5f",
        "e281b632bf6f5feef3b6b70419315732bbf81a549b43f1cc98e11f9f90979666", 4541291,
        "57a73d49e447f603ba8d4e379f52f34981c9729d",
        "29e07fed1c7a5778008415dfe00a170f42be89d2817c78b922bfc3b59048f4da", 4544239),
    "blueprint/frozen_layout.json": (
        "22b9a20035177f06384759eb3f0c22fc285fc118",
        "73e6127b2acb8c6d62c1acbd4e76156e695f7317323fd3ec042b250e09ad7ff6", 5867572,
        "23b90a1a4d1413a479777b4bc623ce9b6a59f2ca",
        "72ecff169eb02a82e2b6055683e5246293bb5f9bc527c28cf815910944e5692c", 5871945),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def load_package(data):
    require(isinstance(data, bytes), "Package must be bytes")
    require(len(data) <= 200000, "Package exceeds approved small-text transport size")
    return validate_package(json.loads(data.decode("utf-8"), object_pairs_hook=reject_duplicate_keys))


def validate_record(record):
    require(isinstance(record, dict), "File record must be an object")
    require(set(record) == {
        "path", "base_git_blob", "base_sha256", "base_bytes",
        "target_git_blob", "target_sha256", "target_bytes", "edits",
    }, "Unexpected file record fields")
    path = record["path"]
    require(isinstance(path, str) and path in IDENTITIES, "Path outside the five-file allowlist")
    fields = ("base_git_blob", "base_sha256", "base_bytes",
              "target_git_blob", "target_sha256", "target_bytes")
    require(tuple(record[name] for name in fields) == IDENTITIES[path], "File identity changed: " + path)
    require(type(record["base_bytes"]) is int and type(record["target_bytes"]) is int,
            "File byte counts must be integers")
    require(isinstance(record["edits"], list) and record["edits"], "Empty or invalid edit list")
    cursor = 0
    for edit in record["edits"]:
        require(isinstance(edit, dict) and set(edit) == {
            "offset", "delete_bytes", "delete_sha256", "insert_utf8",
        }, "Unexpected edit fields")
        offset, length = edit["offset"], edit["delete_bytes"]
        require(type(offset) is int and type(length) is int and length >= 0,
                "Edit offset and length must be nonnegative integers")
        require(cursor <= offset <= offset + length <= record["base_bytes"],
                "Overlapping, unsorted or out-of-range edits")
        require(isinstance(edit["delete_sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", edit["delete_sha256"]) is not None,
                "Invalid deletion digest")
        require(isinstance(edit["insert_utf8"], str) and "\0" not in edit["insert_utf8"],
                "Insert must be literal UTF-8 text without NUL")
        encoded = edit["insert_utf8"].encode("utf-8")
        require(length or encoded, "Empty edit")
        cursor = offset + length
    return record


def validate_package(package):
    require(isinstance(package, dict) and set(package) == {
        "schema", "base_commit", "base_tree", "expected_target_tree",
        "preparation_inventory_sha256", "files",
    }, "Unexpected package fields")
    require(package["schema"] == SCHEMA, "Wrong schema")
    require(package["base_commit"] == BASE_COMMIT and package["base_tree"] == BASE_TREE,
            "Wrong immutable base")
    require(package["expected_target_tree"] == EXPECTED_TARGET_TREE
            and package["preparation_inventory_sha256"] == PREPARATION_SHA256,
            "Prepared whole-tree contract changed")
    require(isinstance(package["files"], list) and len(package["files"]) == 5,
            "Expected exactly five readable files")
    for record in package["files"]:
        validate_record(record)
    require([record["path"] for record in package["files"]] == list(IDENTITIES),
            "File allowlist, order or uniqueness changed")
    return package


def reconstruct_file(record, base_bytes):
    """Return exact target bytes after all per-file identity and edit checks."""
    validate_record(record)
    require(isinstance(base_bytes, bytes), "Base content must be bytes")
    base_bytes.decode("utf-8")
    require(b"\0" not in base_bytes, "Base is not approved readable text")
    require(len(base_bytes) == record["base_bytes"]
            and sha256(base_bytes) == record["base_sha256"]
            and git_blob(base_bytes) == record["base_git_blob"], "Base byte identity mismatch")
    pieces, cursor = [], 0
    for edit in record["edits"]:
        offset, end = edit["offset"], edit["offset"] + edit["delete_bytes"]
        for boundary in (offset, end):
            require(boundary in (0, len(base_bytes)) or base_bytes[boundary] & 0xC0 != 0x80,
                    "Edit splits a UTF-8 code point")
        require(sha256(base_bytes[offset:end]) == edit["delete_sha256"], "Deletion digest mismatch")
        pieces.extend((base_bytes[cursor:offset], edit["insert_utf8"].encode("utf-8")))
        cursor = end
    pieces.append(base_bytes[cursor:])
    target = b"".join(pieces)
    target.decode("utf-8")
    require(len(target) == record["target_bytes"]
            and sha256(target) == record["target_sha256"]
            and git_blob(target) == record["target_git_blob"], "Target byte identity mismatch")
    return target


def verify_prepared_tree(repo, inventory_bytes):
    """Read and validate the already existing 115-file tree; never create a tree."""
    require(sha256(inventory_bytes) == PREPARATION_SHA256, "Prepared inventory identity mismatch")
    inventory = json.loads(inventory_bytes, object_pairs_hook=reject_duplicate_keys)
    require(inventory["baseMain"] == BASE_COMMIT and inventory["baseTree"] == BASE_TREE
            and inventory["preparedIndexTree"] == EXPECTED_TARGET_TREE, "Prepared tree mismatch")
    require(len(inventory["files"]) == inventory["changedFileCount"] == 115, "Wrong inventory scope")
    changed = subprocess.check_output([
        "git", "-C", str(repo), "diff-tree", "-r", "--no-commit-id", "--name-only", "-z",
        BASE_TREE, EXPECTED_TARGET_TREE,
    ]).decode("utf-8").split("\0")
    require(set(changed) - {""} == set(inventory["files"]), "Whole-tree change scope mismatch")
    entries = subprocess.check_output([
        "git", "-C", str(repo), "ls-tree", "-r", "-z", EXPECTED_TARGET_TREE, "--",
        *inventory["files"],
    ]).split(b"\0")
    found = {}
    for entry in entries:
        if not entry:
            continue
        meta, name = entry.split(b"\t", 1)
        mode, kind, blob = meta.decode("ascii").split()
        require(kind == "blob" and mode == "100644", "Unexpected prepared file mode/type")
        found[name.decode("utf-8")] = blob
    require(found == {path: value["gitBlob"] for path, value in inventory["files"].items()},
            "Whole prepared tree blob identities changed")
    for path, identity in IDENTITIES.items():
        row = inventory["files"][path]
        require((row["gitBlob"], row["sha256"], row["bytes"]) == identity[3:],
                "Five-file targets differ from the full prepared inventory")
    return {"prepared_tree": EXPECTED_TARGET_TREE, "prepared_files": 115}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--prepared-inventory", type=Path)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    package_bytes = args.package.read_bytes()
    package = load_package(package_bytes)
    tree = subprocess.check_output([
        "git", "-C", str(args.repo), "rev-parse", BASE_COMMIT + "^{tree}",
    ]).decode().strip()
    require(tree == BASE_TREE, "Repository base tree mismatch")
    outputs = {}
    for record in package["files"]:
        original = subprocess.check_output([
            "git", "-C", str(args.repo), "cat-file", "blob", record["base_git_blob"],
        ])
        outputs[record["path"]] = reconstruct_file(record, original)
    whole_tree = (verify_prepared_tree(args.repo, args.prepared_inventory.read_bytes())
                  if args.prepared_inventory else None)
    # All five files and the optional whole-tree gate pass before any output.
    if args.output_dir is not None:
        args.output_dir.mkdir(parents=True, exist_ok=False)
        for name, data in outputs.items():
            path = args.output_dir / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(json.dumps({
        "status": "passed", "package_bytes": len(package_bytes),
        "package_sha256": sha256(package_bytes),
        "files": {name: {"bytes": len(data), "sha256": sha256(data), "git_blob": git_blob(data)}
                  for name, data in outputs.items()},
        "whole_prepared_tree_verified": whole_tree,
        "external_writes": False, "refs_changed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
