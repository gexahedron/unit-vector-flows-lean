#!/usr/bin/env python3
"""Verify ea06 publication objects and reconstruct the authenticated gzip archive.

Reads either the preparer's local raw-blob directory or an isolated Git object
store fetched independently from GitHub. It never contacts a network, writes a
Git object/ref, expands the raw tar archive, executes Lean, or grants mathematical
acceptance. New local output files contain reconstructed transport bytes only.
"""
from __future__ import annotations

import argparse
import base64
import codecs
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

RUN = 48474703915
ATTEMPT = 2
ARTIFACT = 16369690795
CONTROLLER = "6c8aa9aa9fa9ab6875ca314c1234461663f23892"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
ARCHIVE_SHA = "e7c0a678bec6ab3fa7a1ea51d2d039d7077196b0b5f3d2c4fda9e247ad4bbf2a"
ARCHIVE_BYTES = 130371770
ZIP_SHA = "d109cc864d8a0231eacdb7efff3ea75649cd9c1dff551eff6ed89f7db3697944"
ZIP_BYTES = 130418381
VERIFIER_SHA = "eb420a69de1e3ba73f1036ff075f1b28fceb450715806ea099bb90a3b807cb7c"
PREPARER_SHA = "625734ac7777845a2957a6abcfe333a196125fc3dbc3cb9a955e6b83b37dd6be"
DEST = "docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/"
PART = 192 * 1024
PAYLOAD_CAP = 300 * 1024
METADATA_CAP = 32 * 1024**2
INDEX_CAP = 16 * 1024**2
SUPPORT = {"manifest", "checksum", "authority", "report", "verifier",
           "run_api", "artifacts_api", "invocation"}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def read_bounded(path, limit):
    require(path.is_file() and not path.is_symlink(), "Missing or symlink input: " + str(path))
    require(path.stat().st_size <= limit, "Input exceeds its byte bound: " + str(path))
    raw = path.read_bytes()
    require(len(raw) <= limit, "Input grew beyond its bound")
    return raw


def positive_int(value, limit, label):
    require(type(value) is int and 0 < value <= limit, "Invalid " + label)
    return value


def safe_public_path(path):
    require(isinstance(path, str) and path.startswith(DEST) and "\\" not in path,
            "Unexpected publication destination")
    parts = PurePosixPath(path).parts
    require(path == "/".join(parts) and all(p not in ("", ".", "..") for p in parts),
            "Noncanonical publication path")
    return path


def publication_output_path(output, input_store):
    resolved = output.resolve()
    require(not resolved.is_relative_to(input_store.resolve()),
            "Reconstruction output must be outside the read-only input object store")
    require(not resolved.exists(), "Use a new immutable output directory")
    return resolved


class LocalObjects:
    def __init__(self, directory, expected):
        require(directory.is_dir() and not directory.is_symlink(), "Missing local object directory")
        self.directory = directory.resolve()
        self.expected = expected
        self.check_set()

    def check_set(self):
        entries = list(self.directory.iterdir())
        require(all(p.is_file() and not p.is_symlink() and HEX40.fullmatch(p.name) for p in entries),
                "Unexpected local object-directory entry")
        require({p.name for p in entries} == self.expected, "Local object set differs from inventory")

    def read(self, oid, maximum):
        raw = read_bounded(self.directory / oid, maximum)
        require(blob_sha(raw) == oid, "Local Git blob identity differs")
        return raw

    def close(self):
        self.check_set()


class GitObjects:
    def __init__(self, directory, expected):
        require(directory.is_dir() and not directory.is_symlink(), "Missing isolated Git object store")
        self.directory = directory.resolve()
        self.expected = expected
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update({"GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
                         "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
                         "GIT_OPTIONAL_LOCKS": "0", "GIT_TERMINAL_PROMPT": "0"})
        self.command = ["git", "--no-replace-objects", "--git-dir=" + str(self.directory)]
        require(not (self.directory / "objects/info/alternates").exists()
                and not (self.directory / "info/grafts").exists(),
                "Git alternates/grafts are outside the isolated fetch boundary")
        require(not list((self.directory / "objects/pack").glob("*.promisor")),
                "Promisor objects could cause an implicit network fetch")
        replaces = subprocess.run(self.command + ["for-each-ref", "--format=%(refname)", "refs/replace"],
                                  check=True, capture_output=True, env=self.env).stdout
        require(not replaces.strip(), "Git replacement refs are forbidden")
        config = subprocess.run(self.command + ["config", "--local", "--get-regexp",
                                               r"^(extensions\.partialclone|remote\..*\.promisor)$"],
                                capture_output=True, env=self.env)
        require(config.returncode == 1 and not config.stdout, "Partial-clone configuration is forbidden")
        self.check_set()
        self.process = subprocess.Popen(self.command + ["cat-file", "--batch"],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL, env=self.env)

    def check_set(self):
        result = subprocess.run(self.command + ["cat-file", "--batch-all-objects",
                                                "--batch-check=%(objectname) %(objecttype)"],
                                check=True, capture_output=True, env=self.env)
        require(len(result.stdout) <= 1024 * 1024, "Unexpectedly large fetched object inventory")
        rows = [line.split() for line in result.stdout.decode("ascii").splitlines()]
        require(all(len(row) == 2 and HEX40.fullmatch(row[0]) and row[1] == "blob" for row in rows),
                "Fetched store contains a non-blob or malformed object")
        require(len(rows) == len({row[0] for row in rows}) and {row[0] for row in rows} == self.expected,
                "Fetched object set differs from the exact inventory plus inventory blob")

    def read(self, oid, maximum):
        require(HEX40.fullmatch(oid), "Malformed requested Git identity")
        self.process.stdin.write((oid + "\n").encode("ascii"))
        self.process.stdin.flush()
        header = self.process.stdout.readline(256)
        fields = header.decode("ascii").strip().split()
        require(len(fields) == 3 and fields[0] == oid and fields[1] == "blob", "Missing fetched blob")
        size = int(fields[2])
        require(0 <= size <= maximum, "Fetched blob exceeds its bound")
        raw = self.process.stdout.read(size)
        require(len(raw) == size and self.process.stdout.read(1) == b"\n", "Truncated Git batch output")
        require(blob_sha(raw) == oid, "Fetched object bytes have the wrong Git identity")
        return raw

    def close(self):
        self.process.stdin.close()
        require(self.process.stdout.read(1) == b"", "Unexpected trailing Git batch output")
        require(self.process.wait() == 0, "Git batch reader failed")
        self.check_set()


def main():
    checker_sha = file_sha(Path(__file__))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, required=True)
    parser.add_argument("--inventory-sha256", required=True)
    parser.add_argument("--inventory-git-blob", required=True)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--objects-directory", type=Path)
    source.add_argument("--git-dir", type=Path)
    parser.add_argument("--output", type=Path, required=True,
                        help="New local directory for byte reconstruction and the read-only report")
    args = parser.parse_args()
    raw_index = read_bounded(args.inventory, INDEX_CAP)
    require(HEX64.fullmatch(args.inventory_sha256) and sha(raw_index) == args.inventory_sha256,
            "Expected immutable publication inventory SHA256 differs")
    require(HEX40.fullmatch(args.inventory_git_blob) and blob_sha(raw_index) == args.inventory_git_blob,
            "Expected publication inventory Git identity differs")
    index = parse_json(raw_index)
    require(index["schema"] == "jain-ea06-compressed-publication-inventory/v1"
            and index["repository"] == "gexahedron/unit-vector-flows-lean"
            and index["destination"] == DEST and index["run_id"] == RUN
            and index["attempt"] == ATTEMPT and index["artifact_id"] == ARTIFACT
            and index["controller_commit"] == CONTROLLER and index["proof_commit"] == PROOF
            and index["immutable_verifier_sha256"] == VERIFIER_SHA
            and index["preparer_sha256"] == PREPARER_SHA
            and index["part_decoded_maximum"] == PART and index["inputs_stable"] is True
            and index["index_self_included"] is False
            and index["object_files"] == "objects/<expected_git_blob>", "Unexpected publication pins")
    require(index["outer_zip"]["bytes"] == ZIP_BYTES and index["outer_zip"]["sha256"] == ZIP_SHA,
            "Authenticated outer artifact binding differs")
    require(set(index["supporting"]) == SUPPORT and set(index["input_sha256"]) == SUPPORT | {"archive", "outer_zip"},
            "Supporting input inventory differs")
    require(index["input_sha256"]["archive"] == ARCHIVE_SHA
            and index["input_sha256"]["outer_zip"] == ZIP_SHA, "Original input hashes differ")
    files = index["files"]
    require(type(files) is dict and 0 < len(files) < 20000, "Invalid publication file count")
    for path, row in files.items():
        safe_public_path(path)
        require(set(row) == {"bytes", "sha256", "expected_git_blob"}, "Unexpected file metadata")
        positive_int(row["bytes"], PAYLOAD_CAP, "payload byte count")
        require(HEX64.fullmatch(row["sha256"]) and HEX40.fullmatch(row["expected_git_blob"]),
                "Malformed payload hashes")
    expected_objects = {row["expected_git_blob"] for row in files.values()}
    if args.git_dir:
        reader = GitObjects(args.git_dir, expected_objects | {args.inventory_git_blob})
        require(reader.read(args.inventory_git_blob, INDEX_CAP) == raw_index,
                "Actually fetched inventory blob differs from prepared inventory")
    else:
        reader = LocalObjects(args.objects_directory, expected_objects)
    output = publication_output_path(args.output, args.git_dir or args.objects_directory)
    output.mkdir(parents=True)
    seen = set()

    def payload(row, expected_path):
        require(row["path"] == expected_path and expected_path not in seen,
                "Wrong or repeated publication path")
        require(expected_path in files and {k: row[k] for k in ("bytes", "sha256", "expected_git_blob")} == files[expected_path],
                "Part/file metadata differs from exact inventory")
        raw = reader.read(row["expected_git_blob"], PAYLOAD_CAP)
        require(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Payload byte identity differs")
        seen.add(expected_path)
        return raw

    def binary(record, relative, target, bound):
        require(set(record) == {"bytes", "sha256", "parts", "representation"}
                and record["representation"] == "ordered base64-decoded concatenation",
                "Unknown binary transport representation")
        total = positive_int(record["bytes"], bound, "binary size")
        require(HEX64.fullmatch(record["sha256"]) and type(record["parts"]) is list
                and len(record["parts"]) == (total + PART - 1) // PART, "Wrong binary partition count")
        h, offset = hashlib.sha256(), 0
        with target.open("xb") as stream:
            for number, row in enumerate(record["parts"]):
                require(set(row) == {"path", "bytes", "sha256", "expected_git_blob", "encoding",
                                     "decoded_offset", "decoded_bytes", "decoded_sha256"}, "Unknown part metadata")
                require(row["encoding"] == "base64-lines" and row["decoded_offset"] == offset,
                        "Noncontiguous part offsets or wrong encoding")
                raw = payload(row, DEST + relative + f"/part-{number:05d}.bin.b64")
                decoded = base64.b64decode(b"".join(raw.splitlines()), validate=True)
                require(base64.encodebytes(decoded) == raw, "Noncanonical base64-lines payload")
                length = min(PART, total - offset)
                require(len(decoded) == length == row["decoded_bytes"]
                        and sha(decoded) == row["decoded_sha256"], "Decoded part bytes differ")
                stream.write(decoded)
                h.update(decoded)
                offset += length
        require(offset == total and h.hexdigest() == record["sha256"], "Reassembled binary hash differs")
        return {"bytes": offset, "sha256": h.hexdigest(), "parts": len(record["parts"])}

    require(index["archive"]["bytes"] == ARCHIVE_BYTES and index["archive"]["sha256"] == ARCHIVE_SHA,
            "Archive does not match the actual authenticated acquisition")
    archive_result = binary(index["archive"], "raw-archive", output / "evidence.tar.gz", 2 * 1024**3)
    supporting = {}
    for name in sorted(SUPPORT):
        record = index["supporting"][name]
        positive_int(record["raw_bytes"], METADATA_CAP, "supporting raw size")
        require(record["raw_sha256"] == index["input_sha256"][name], "Supporting input hash differs")
        target = output / (name + ".txt")
        if record["representation"] == "exact-utf8":
            require(set(record) == {"representation", "raw_bytes", "raw_sha256", "file"}
                    and record["raw_bytes"] <= PART, "Wrong exact UTF-8 representation")
            row = record["file"]
            require(set(row) == {"path", "bytes", "sha256", "expected_git_blob"}, "Unknown metadata file record")
            raw = payload(row, DEST + "support/" + name + ".txt")
            raw.decode("utf-8")
            target.write_bytes(raw)
        else:
            require(record["representation"] == "gzip of exact original UTF-8 bytes, then ordered base64 parts"
                    and set(record) == {"representation", "raw_bytes", "raw_sha256", "gzip"}
                    and record["raw_bytes"] > PART, "Wrong compressed metadata representation")
            compressed = output / (name + ".txt.gz")
            binary(record["gzip"], "support/" + name, compressed, METADATA_CAP + 1024**2)
            length, decoder = 0, codecs.getincrementaldecoder("utf-8")()
            with gzip.open(compressed, "rb") as source_stream, target.open("xb") as destination:
                while raw := source_stream.read(64 * 1024):
                    length += len(raw)
                    require(length <= record["raw_bytes"], "Metadata gzip exceeds declared bound")
                    decoder.decode(raw)
                    destination.write(raw)
                decoder.decode(b"", final=True)
        require(target.stat().st_size == record["raw_bytes"] and file_sha(target) == record["raw_sha256"],
                "Reconstructed metadata differs from original raw input")
        supporting[name] = read_bounded(target, METADATA_CAP)
    require(seen == set(files), "Publication inventory contains an unconsumed or missing path")
    report, invocation = parse_json(supporting["report"]), parse_json(supporting["invocation"])
    authority = parse_json(supporting["authority"])
    require(report["schema"] == "jain-ea06-independent-staged-packet-reconciliation/v1"
            and report["review_script_sha256"] == VERIFIER_SHA and report["hosted_run"] == RUN
            and report["attempt"] == ATTEMPT and report["controller_commit"] == CONTROLLER
            and report["proof_commit"] == PROOF and report["github_artifact_id"] == ARTIFACT
            and report["archive_bytes"] == ARCHIVE_BYTES and report["archive_sha256"] == ARCHIVE_SHA
            and report["outer_zip_sha256"] == ZIP_SHA
            and report["manifest_sha256"] == sha(supporting["manifest"])
            and report["external_authority_sha256"] == sha(supporting["authority"])
            and report["seven_prerequisites_passed"] is True
            and report["thirteen_owned_fresh_roots_passed"] is True
            and report["all_compiler_import_artifacts_reconciled"] is True,
            "Preserved v5 report is not bound to the actual producer/archive")
    require(invocation["schema"] == "jain-ea06-actual-verifier-invocation/v1"
            and invocation["exit_code"] == 0 and invocation["verifier_sha256"] == VERIFIER_SHA
            and invocation["report_sha256"] == sha(supporting["report"])
            and invocation["authority_sha256"] == sha(supporting["authority"])
            and invocation["archive_sha256"] == ARCHIVE_SHA, "Preserved verifier invocation differs")
    artifact, run = authority["artifact"], authority["run"]
    require(authority["schema"] == "jain-ea06-authenticated-github-acquisition/v1"
            and authority["download"]["method"] == "github_download_workflow_artifact"
            and authority["download"]["artifact_id"] == ARTIFACT
            and run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["head_sha"] == CONTROLLER and artifact["id"] == ARTIFACT
            and artifact["name"] == f"continuation-injectivity-ea06-staged-raw-{RUN}-{ATTEMPT}"
            and artifact["digest"] == "sha256:" + ZIP_SHA and artifact["size_in_bytes"] == ZIP_BYTES
            and index["outer_zip"]["authority_sha256"] == sha(supporting["authority"]),
            "Preserved independent GitHub authority differs")
    require(parse_json(supporting["run_api"]) == run
            and [a for a in parse_json(supporting["artifacts_api"])["artifacts"] if a["id"] == ARTIFACT] == [artifact],
            "Preserved API snapshots differ from effective authority")
    require(sha(supporting["verifier"]) == VERIFIER_SHA
            and supporting["checksum"].decode("utf-8").split() == [ARCHIVE_SHA, "evidence.tar.gz"],
            "Preserved verifier source or archive checksum differs")
    reader.close()
    require(read_bounded(args.inventory, INDEX_CAP) == raw_index, "Inventory changed during verification")
    require(file_sha(Path(__file__)) == checker_sha, "Checker source changed during verification")
    result = {
        "schema": "jain-ea06-read-only-publication-reassembly/v1", "run_id": RUN,
        "attempt": ATTEMPT, "artifact_id": ARTIFACT, "controller_commit": CONTROLLER,
        "proof_commit": PROOF, "mode": "independently fetched Git objects" if args.git_dir else "local prepared payloads",
        "inventory_sha256": sha(raw_index), "inventory_git_blob": args.inventory_git_blob,
        "checker_sha256": checker_sha, "preparer_sha256": PREPARER_SHA,
        "payload_paths": len(files), "unique_payload_blobs": len(expected_objects),
        "all_payload_sha256_and_git_blob_identities_verified": True,
        "exact_publication_path_set_verified": True,
        "inventory_blob_fetched_and_verified": bool(args.git_dir),
        "archive": archive_result, "all_eight_supporting_inputs_reconstructed_exactly": True,
        "supporting_input_sha256": {name: sha(raw) for name, raw in sorted(supporting.items())},
        "git_writes": 0, "network_calls": 0, "raw_tar_expansions": 0,
        "mathematical_acceptance": "none; this independently verifies publication byte identity only",
    }
    (output / "reassembly-report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
