#!/usr/bin/env python3
"""Transport exactly eight independently reviewed blueprint text outputs.

This is a transport controller, not a mathematical or generated-diff reviewer.
The manifest pin must be filled only after the actual local eight-output review.
Only plain UTF-8 parts at this controller's own immutable source commit are read.
No archive, base64, binary, compiler, renderer, Git tree/ref or status is used.
All eight complete byte strings are verified before the first permitted POST.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import sys
import urllib.error
import urllib.request


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH_REF = "refs/heads/work/continuation-local-fullness-metadata-transport-4f58"
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
ROOT_PREFIX = "docs/validation/continuation-local-fullness-4f58/metadata-transport/"
MANIFEST_PATH = ROOT_PREFIX + "manifest.json"
PARTS_PREFIX = ROOT_PREFIX + "parts/"
# Intentionally fail closed until the final independently reviewed bytes exist.
MANIFEST_SHA256 = "0c395fb521fc2d0a3af83465159d860a7ca704594b11e88518fe133f5a8dc91f"
MANIFEST_BYTES = 17517
MAX_MANIFEST_BYTES = 256 * 1024
MAX_PART_BYTES = 384 * 1024
MAX_FILE_BYTES = 8 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024
MAX_TOTAL_PARTS = 128
OUTPUT_PATHS = (
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/README.md",
    "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
)


class TransportError(Exception):
    """Only deliberately non-sensitive diagnostic text belongs here."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise TransportError(message)


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def git_blob_sha1(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def hex_hash(value, length: int) -> bool:
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None


def integer(value, low: int, high: int) -> bool:
    return type(value) is int and low <= value <= high


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def json_object(raw: bytes) -> dict:
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise TransportError("Invalid UTF-8 JSON") from error
    require(isinstance(value, dict), "Expected a JSON object")
    return value


def verified_text(raw: bytes, expected: dict, maximum: int) -> str:
    require(integer(expected.get("bytes"), 1, maximum), "Invalid fixed byte bound")
    require(len(raw) == expected["bytes"] and sha256(raw) == expected["sha256"] and
            git_blob_sha1(raw) == expected["gitBlobSha1"], "Reviewed text identity mismatch")
    require(b"\0" not in raw and not raw.startswith((b"PK\x03\x04", b"\x1f\x8b")),
            "Expected plain text, never an archive or binary payload")
    try:
        return raw.decode("utf-8")
    except UnicodeError as error:
        raise TransportError("Selected bytes are not UTF-8 text") from error


def checked_manifest(raw: bytes) -> dict:
    require(hex_hash(MANIFEST_SHA256, 64) and integer(MANIFEST_BYTES, 1, MAX_MANIFEST_BYTES),
            "Final reviewed manifest is not pinned; no transport is permitted")
    require(len(raw) == MANIFEST_BYTES and sha256(raw) == MANIFEST_SHA256,
            "Reviewed manifest identity mismatch")
    value = json_object(raw)
    require(set(value) == {"schema", "scope", "proofSourceCommit", "publicationBaseCommit",
                          "acceptedEvidenceCommit", "acceptedBindingsSha256",
                          "generatedDiffReviewSha256", "files"}, "Unexpected manifest fields")
    require(value["schema"] == "continuation-local-fullness-reviewed-metadata-text/v1" and
            value["scope"] == "Exact eight locally generated and independently reviewed blueprint outputs" and
            value["proofSourceCommit"] == PROOF_COMMIT,
            "Incorrect reviewed manifest scope")
    require(hex_hash(value["publicationBaseCommit"], 40) and
            hex_hash(value["acceptedEvidenceCommit"], 40) and
            hex_hash(value["acceptedBindingsSha256"], 64) and
            hex_hash(value["generatedDiffReviewSha256"], 64), "Invalid immutable review binding")
    require(isinstance(value["files"], list) and len(value["files"]) == len(OUTPUT_PATHS),
            "Expected exactly eight reviewed outputs")
    total_bytes = 0
    total_parts = 0
    for number, (record, expected_path) in enumerate(zip(value["files"], OUTPUT_PATHS), 1):
        require(isinstance(record, dict) and set(record) == {
            "path", "bytes", "sha256", "gitBlobSha1", "parts"}, "Unexpected output record")
        require(record["path"] == expected_path and
                integer(record["bytes"], 1, MAX_FILE_BYTES) and
                hex_hash(record["sha256"], 64) and hex_hash(record["gitBlobSha1"], 40),
                "Invalid output path or identity")
        require(isinstance(record["parts"], list) and 1 <= len(record["parts"]) <= MAX_TOTAL_PARTS,
                "Invalid part count")
        count = 0
        for index, part in enumerate(record["parts"], 1):
            require(isinstance(part, dict) and set(part) == {
                "path", "bytes", "sha256", "gitBlobSha1"}, "Unexpected part record")
            expected_part = PARTS_PREFIX + f"{number:02d}/part-{index:04d}.txt"
            require(part["path"] == expected_part and
                    integer(part["bytes"], 1, MAX_PART_BYTES) and
                    hex_hash(part["sha256"], 64) and hex_hash(part["gitBlobSha1"], 40),
                    "Invalid fixed part path or identity")
            count += part["bytes"]
        require(count == record["bytes"], "Part and complete-file byte counts disagree")
        total_parts += len(record["parts"])
        total_bytes += record["bytes"]
    require(total_parts <= MAX_TOTAL_PARTS and total_bytes <= MAX_TOTAL_BYTES,
            "Reviewed text selection exceeds exact transport limits")
    return value


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def public_text_get(commit: str, path: str, maximum: int) -> bytes:
    """Unauthenticated GETs only: no secret header exists on this code path."""
    require(hex_hash(commit, 40), "Invalid source commit")
    require(path == MANIFEST_PATH or
            re.fullmatch(re.escape(PARTS_PREFIX) + r"0[1-8]/part-[0-9]{4}\.txt", path) is not None,
            "Unexpected public text path")
    request = urllib.request.Request(
        "https://raw.githubusercontent.com/" + REPOSITORY + "/" + commit + "/" + path,
        headers={"User-Agent": "continuation-metadata-text-4f58"}, method="GET")
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            require(response.status == 200, "Unexpected public text response")
            raw = response.read(maximum + 1)
    except urllib.error.HTTPError as error:
        raise TransportError("Public text GET failed with status " + str(error.code)) from None
    except (urllib.error.URLError, OSError) as error:
        raise TransportError("Public text GET transport failed") from error
    require(len(raw) <= maximum, "Public text response exceeds fixed size")
    return raw


def local_text_get(root: pathlib.Path, path: str, maximum: int) -> bytes:
    target = root / path
    require(target.resolve().is_relative_to(root.resolve()) and target.is_file() and
            not target.is_symlink(), "Invalid local reviewed text path")
    with target.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(len(raw) <= maximum, "Local text exceeds fixed size")
    return raw


def checked_outputs(manifest: dict, read) -> list[tuple[dict, str]]:
    outputs = []
    for record in manifest["files"]:
        parts = []
        for part in record["parts"]:
            raw = read(part["path"], part["bytes"])
            verified_text(raw, part, MAX_PART_BYTES)
            parts.append(raw)
        joined = b"".join(parts)
        text = verified_text(joined, record, MAX_FILE_BYTES)
        if record["path"].endswith(".json"):
            json_object(joined)
        outputs.append((record, text))
    require(len(outputs) == 8, "Incorrect reviewed output count")
    return outputs


def create_text_blob(token: str, record: dict, text: str) -> str:
    # No caller-supplied endpoint or encoding, and no retry after a POST.
    verified_text(text.encode("utf-8"), record, MAX_FILE_BYTES)
    payload = json.dumps({"content": text, "encoding": "utf-8"}, ensure_ascii=False).encode("utf-8")
    require(len(payload) <= 20 * 1024 * 1024, "Unexpected UTF-8 blob request size")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/git/blobs", data=payload,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "Content-Type": "application/json; charset=utf-8",
                 "User-Agent": "continuation-metadata-text-4f58"}, method="POST")
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=90) as response:
            require(response.status == 201, "Unexpected Git blob creation status")
            raw = response.read(65537)
    except urllib.error.HTTPError as error:
        raise TransportError("Git blob POST failed with status " + str(error.code)) from None
    except (urllib.error.URLError, OSError) as error:
        raise TransportError("Git blob POST outcome is uncertain; inspect object before retry") from error
    require(len(raw) <= 65536, "Unexpected Git blob response size")
    reply = json_object(raw)
    require(reply.get("sha") == record["gitBlobSha1"], "Returned Git blob identity mismatch")
    return reply["sha"]


def save_receipt(destination: pathlib.Path, value: dict) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix(destination.suffix + ".tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, destination)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inspect", "publish"))
    parser.add_argument("--local-root", type=pathlib.Path,
                        help="Local root containing exact public text parts; inspect only")
    parser.add_argument("--output", type=pathlib.Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), "Refusing to overwrite an existing transport receipt")
    receipt = {
        "schema": "continuation-local-fullness-eight-text-blob-transport/v1",
        "mode": args.mode,
        "scope": "Transport only; no mathematical or generated-diff acceptance",
        "proofSourceCommit": PROOF_COMMIT,
        "manifestPath": MANIFEST_PATH,
        "manifestSha256": MANIFEST_SHA256,
        "sourceSha256": sha256(pathlib.Path(__file__).read_bytes()),
        "selected": [], "uploaded": [],
        "permittedWrite": "Only POST /repos/gexahedron/unit-vector-flows-lean/git/blobs with encoding=utf-8",
        "excluded": ["Opaque archives", "Binary or base64 data", "Private artifacts",
                     "Rendering or clock changes", "Tree/ref/status/PR updates"],
    }
    phase = "validate-static-manifest-pin"
    try:
        require(hex_hash(MANIFEST_SHA256, 64) and integer(MANIFEST_BYTES, 1, MAX_MANIFEST_BYTES),
                "Final reviewed manifest is not pinned; no transport is permitted")
        if args.mode == "inspect":
            require(args.local_root is not None, "Inspect requires a local text root")
            read = lambda path, maximum: local_text_get(args.local_root, path, maximum)
        else:
            require(args.local_root is None, "Publish cannot read caller-supplied local text")
            require(os.environ.get("GITHUB_ACTIONS") == "true" and
                    os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
                    os.environ.get("GITHUB_REF") == BRANCH_REF and
                    os.environ.get("GITHUB_EVENT_NAME") == "push",
                    "Publish is restricted to the exact dedicated repository/branch/event")
            commit = os.environ.get("GITHUB_SHA", "")
            require(hex_hash(commit, 40), "Invalid publisher source commit")
            receipt["publisherCommit"] = commit
            read = lambda path, maximum: public_text_get(commit, path, maximum)
        phase = "read-fixed-manifest"
        manifest = checked_manifest(read(MANIFEST_PATH, MANIFEST_BYTES))
        receipt.update({key: manifest[key] for key in (
            "publicationBaseCommit", "acceptedEvidenceCommit", "acceptedBindingsSha256",
            "generatedDiffReviewSha256")})
        phase = "verify-all-eight-complete-text-outputs"
        outputs = checked_outputs(manifest, read)
        receipt["selected"] = [{key: record[key] for key in (
            "path", "bytes", "sha256", "gitBlobSha1")} for record, _ in outputs]
        receipt["allEightVerifiedBeforeAnyPost"] = True
        receipt["totalBytes"] = sum(record["bytes"] for record, _ in outputs)
        receipt["status"] = "eight-exact-reviewed-text-outputs-verified"
        save_receipt(args.output, receipt)
        if args.mode == "publish":
            # Credential access occurs only after all public bytes are verified.
            token = os.environ.get("GITHUB_TOKEN", "")
            require(bool(token) and "\n" not in token and "\r" not in token,
                    "Missing runner GitHub token")
            for record, text in outputs:
                phase = "create-reviewed-text-blob-" + record["path"]
                returned = create_text_blob(token, record, text)
                receipt["uploaded"].append({
                    **{key: record[key] for key in ("path", "bytes", "sha256", "gitBlobSha1")},
                    "returnedGitBlobSha1": returned, "encoding": "utf-8"})
                save_receipt(args.output, receipt)
                print(json.dumps({"verifiedTextBlob": record["path"], "gitBlobSha1": returned}), flush=True)
        receipt["status"] = ("eight-unreferenced-reviewed-text-blobs-verified" if args.mode == "publish"
                             else "eight-reviewed-text-outputs-locally-verified")
        save_receipt(args.output, receipt)
        print(json.dumps({"status": receipt["status"], "selected": len(receipt["selected"]),
                          "uploaded": len(receipt["uploaded"])}), flush=True)
        return 0
    except Exception as error:
        receipt["status"] = "stopped-without-final-transport-acceptance"
        receipt["stoppedPhase"] = phase
        receipt["errorType"] = type(error).__name__
        receipt["error"] = str(error) if isinstance(error, TransportError) else "Non-sensitive failure diagnostic"
        save_receipt(args.output, receipt)
        print(json.dumps({"status": receipt["status"], "phase": phase,
                          "errorType": type(error).__name__, "error": receipt["error"]}), flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
