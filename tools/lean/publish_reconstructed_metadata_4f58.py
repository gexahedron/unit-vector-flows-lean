#!/usr/bin/env python3
"""Publish only the exact eight previously reviewed blueprint text byte strings.

The separate pinned reconstruction program has no token and no write API.
This wrapper independently rechecks its source, receipt and all eight complete
UTF-8 output files against fixed original identities before reading a token.
It never creates a tree, commit, ref, status, PR, archive or compiled artifact.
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
BRANCH_REF = "refs/heads/work/continuation-local-fullness-reconstruction-4f58"
MANIFEST_COMMIT = "f38197cc19f3f48a54cf317387964b4c306170f9"
MANIFEST_PATH = "docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-58abe02d.json"
MANIFEST_SHA256 = "ebd6f68b62324fe5ad1d74837fa850f7d7bc5bd7318d47904b013f8780dbc17a"
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
PROOF_RUN_ID = 48451753075
PUBLICATION_BASE = "58abe02da7f225570adffc57046f083269e20a33"
EVIDENCE_COMMIT = "d920e3f64c54f799f56621f9dea24eab8129ad99"
BINDINGS_SHA256 = "c7132ba5834a677beac977498497bddbe8a5e0cb6d8306bbc65696f1d3f26e63"
OUTPUT_REVIEW_SHA256 = "d41c9182b380550dd7d423d204301ffc705bdf7a82b7bf7844f03199e38669e9"
ACCEPTED_TIMESTAMP = "2026-12-10T08:21:33.544879+00:00"
RECONSTRUCTION_SOURCE_NAME = "reconstruct_reviewed_metadata_4f58.py"
RECONSTRUCTION_SOURCE_SHA256 = "674166da90fad24dd46a5f1ab496f4861871532402b06c87dcd6fd918e39a09e"
RECONSTRUCTION_SOURCE_BYTES = 25984
OUTPUT_DIRECTORY_NAME = "continuation-reconstruction-output-4f58"
RECEIPT_DIRECTORY_NAME = "continuation-reconstruction-publication-4f58"
MAX_FILE_BYTES = 8 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024
OUTPUT_PATHS = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json", "blueprint/evidence/complete-source-audit.json",
    "blueprint/README.md",
    "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
    "blueprint/index.html", "blueprint/dependency_graph.svg",
)
FILES = [
    {
        "path": "blueprint/milestones.json",
        "bytes": 1959448,
        "sha256": "ddbe1210c16ebad539a79d43cfaf597226b75b70e64d62583b483e80d46d13c6",
        "gitBlobSha1": "02a04af7b9bbe30efe96d617586f753ce6da4b4e"
    },
    {
        "path": "blueprint/atomic/catalogue.json",
        "bytes": 3194574,
        "sha256": "802c059a4617bcf533f8c7387529d8ecbdff55938c5a6ab59dbb0d9029aa3638",
        "gitBlobSha1": "4b201a330dd04a88591c3b318d9b0ae326acbeaa"
    },
    {
        "path": "blueprint/atomic/manifest.json",
        "bytes": 520069,
        "sha256": "edee504d0460eedda2965177e9605241a56f5923eabcbfd9f6f51148072d86d7",
        "gitBlobSha1": "302da8699054a69268fe0bf48ac204757526ab33"
    },
    {
        "path": "blueprint/evidence/complete-source-audit.json",
        "bytes": 4315118,
        "sha256": "d62af4ee08f8a9a25d91b137285d11bbb0b78f2d6dc89eeddda842639e2f366f",
        "gitBlobSha1": "8b0f5bab84e8ca391c3ed19482561beecac032c9"
    },
    {
        "path": "blueprint/README.md",
        "bytes": 70654,
        "sha256": "0549bf9e0f30621ee95fcd2343b7983ac27f206146f51f9a4534d3a5d241aafb",
        "gitBlobSha1": "2fb3d919ac45118bc1c1658954ffb6e79f5c2983"
    },
    {
        "path": "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
        "bytes": 3076,
        "sha256": "836b61eb0cb2c28154efc28f7d1286aa031a148cae478529c343f99cbd7e24dc",
        "gitBlobSha1": "b7181ff3175f52729a23a6aacb392aa04a6a0fa5"
    },
    {
        "path": "blueprint/index.html",
        "bytes": 4354037,
        "sha256": "baa4e5ea7d06b1fda54e6eb2075508c73b88001aced92dfbe4e3436f1409a44a",
        "gitBlobSha1": "8e4c9cde801e741953213211b9766e7235dec3cc"
    },
    {
        "path": "blueprint/dependency_graph.svg",
        "bytes": 1611163,
        "sha256": "55e51d89ccc211e2e1f80f81510a0321dcb0d59ef401b2c694f71abf0cb0aa89",
        "gitBlobSha1": "ad53a92a0058c3a7fd051025820287ddf1f43d19"
    }
]


class PublicationError(Exception):
    """Only deliberately non-sensitive diagnostics belong here."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise PublicationError(message)


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def git_blob_sha1(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def json_object(raw: bytes) -> dict:
    try:
        result = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise PublicationError("Invalid UTF-8 JSON object") from error
    require(isinstance(result, dict), "Expected a JSON object")
    return result


def read_regular(root: pathlib.Path, relative: str, maximum: int) -> bytes:
    target = root / relative
    require(target.is_file() and not target.is_symlink() and
            target.resolve().is_relative_to(root.resolve()), "Invalid fixed output file")
    with target.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(len(raw) <= maximum, "Fixed output exceeds its exact bound")
    return raw


def verify_text(raw: bytes, spec: dict) -> str:
    require(0 < spec["bytes"] <= MAX_FILE_BYTES and len(raw) == spec["bytes"] and
            sha256(raw) == spec["sha256"] and git_blob_sha1(raw) == spec["gitBlobSha1"],
            "Original reviewed output byte identity mismatch")
    require(b"\0" not in raw and not raw.startswith((b"PK\x03\x04", b"\x1f\x8b")),
            "Expected plain UTF-8 text, never binary or an archive")
    try:
        text = raw.decode("utf-8")
    except UnicodeError as error:
        raise PublicationError("Original reviewed output is not UTF-8") from error
    if spec["path"].endswith(".json"):
        json_object(raw)
    return text


def require_final_pins() -> None:
    for value in (MANIFEST_COMMIT, PROOF_COMMIT, PUBLICATION_BASE, EVIDENCE_COMMIT):
        require(re.fullmatch("[0-9a-f]{40}", value) is not None,
                "Final immutable publication input pins are not ready")
    for value in (MANIFEST_SHA256, BINDINGS_SHA256, OUTPUT_REVIEW_SHA256,
                  RECONSTRUCTION_SOURCE_SHA256):
        require(re.fullmatch("[0-9a-f]{64}", value) is not None,
                "Final independently accepted publication pins are not ready")
    require(re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{6})?\+00:00",
                         ACCEPTED_TIMESTAMP) is not None,
            "Final reviewed generated timestamp is not ready")
    require(len(FILES) == 8 and [spec["path"] for spec in FILES] == list(OUTPUT_PATHS),
            "Final eight independently reviewed output identities are not ready")


def checked_reconstruction(root: pathlib.Path, source: pathlib.Path):
    require_final_pins()
    require(re.fullmatch("[0-9a-f]{64}", RECONSTRUCTION_SOURCE_SHA256) is not None and
            0 < RECONSTRUCTION_SOURCE_BYTES <= 128 * 1024,
            "Reconstruction source is not finally pinned; publication is disabled")
    require(source.name == RECONSTRUCTION_SOURCE_NAME and source.is_file() and
            not source.is_symlink(), "Invalid pinned reconstruction source")
    with source.open("rb") as stream:
        source_raw = stream.read(RECONSTRUCTION_SOURCE_BYTES + 1)
    require(len(source_raw) == RECONSTRUCTION_SOURCE_BYTES and
            sha256(source_raw) == RECONSTRUCTION_SOURCE_SHA256,
            "Pinned reconstruction source changed")
    receipt_raw = read_regular(root, "reconstruction-receipt.json", 128 * 1024)
    receipt = json_object(receipt_raw)
    required = {
        "schema": "continuation-local-fullness-exact-metadata-reconstruction/v1",
        "result": "exact-reviewed-bytes-reconstructed",
        "publicationBaseCommit": PUBLICATION_BASE,
        "acceptedEvidenceCommit": EVIDENCE_COMMIT,
        "proofSourceCommit": PROOF_COMMIT,
        "acceptedBindingsSha256": BINDINGS_SHA256,
        "generatedDiffReviewSha256": OUTPUT_REVIEW_SHA256,
        "originalManifestCommit": MANIFEST_COMMIT,
        "originalManifestPath": MANIFEST_PATH,
        "originalManifestSha256": MANIFEST_SHA256,
        "acceptedGeneratedTimestamp": ACCEPTED_TIMESTAMP,
        "noLeanRun": True,
        "byteReconstructionOnly": True,
    }
    for key, expected in required.items():
        require(receipt.get(key) == expected, "Reconstruction receipt binding mismatch: " + key)
    inventory = receipt.get("outputs")
    require(isinstance(inventory, list) and len(inventory) == 8 and
            all(isinstance(row, dict) and set(row) == {"path", "bytes", "sha256", "gitBlobSha1"}
                for row in inventory), "Invalid reconstruction output inventory")
    indexed = {row["path"]: row for row in inventory}
    require(len(indexed) == 8 and set(indexed) == {row["path"] for row in FILES},
            "Reconstruction inventory must contain exactly the eight fixed paths")
    for spec in FILES:
        require(indexed[spec["path"]] == spec, "Reconstruction inventory differs from original byte review")
    outputs = []
    for spec in FILES:
        raw = read_regular(root, spec["path"], spec["bytes"])
        outputs.append((spec, verify_text(raw, spec)))
    require(len(outputs) == 8 and sum(spec["bytes"] for spec, _ in outputs) <= MAX_TOTAL_BYTES,
            "Invalid fixed text output selection")
    return outputs, sha256(receipt_raw)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def create_text_blob(token: str, spec: dict, text: str) -> str:
    # This is the sole permitted network write and has no retry path.
    verify_text(text.encode("utf-8"), spec)
    payload = json.dumps({"content": text, "encoding": "utf-8"}, ensure_ascii=False).encode("utf-8")
    require(len(payload) <= 20 * 1024 * 1024, "Unexpected text request size")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/git/blobs", data=payload,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "Content-Type": "application/json; charset=utf-8",
                 "User-Agent": "continuation-exact-metadata-reconstruction-4f58"},
        method="POST")
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=90) as response:
            require(response.status == 201, "Unexpected Git blob creation status")
            raw = response.read(65537)
    except urllib.error.HTTPError as error:
        raise PublicationError("Git blob POST failed with status " + str(error.code)) from None
    except (urllib.error.URLError, OSError) as error:
        raise PublicationError("Git blob POST outcome is uncertain; inspect object before retry") from error
    require(len(raw) <= 65536, "Unexpected Git blob response size")
    response_object = json_object(raw)
    require(response_object.get("sha") == spec["gitBlobSha1"], "Returned Git blob identity mismatch")
    return response_object["sha"]


def checkpoint_receipt(destination: pathlib.Path, receipt: dict) -> None:
    # Log the complete small receipt before disk I/O, so a confirmed POST is not
    # lost if the runner's filesystem subsequently fails.
    print("CONTINUATION_RECONSTRUCTION_RECEIPT_V1 " +
          json.dumps(receipt, ensure_ascii=False, separators=(",", ":")), flush=True)
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix(destination.suffix + ".tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(receipt, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, destination)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inspect", "publish"))
    parser.add_argument("--output-root", required=True, type=pathlib.Path)
    parser.add_argument("--reconstruction-source", required=True, type=pathlib.Path)
    parser.add_argument("--receipt", required=True, type=pathlib.Path)
    args = parser.parse_args()
    require(not args.receipt.exists(), "Refusing to overwrite an existing publication receipt")
    receipt = {
        "schema": "continuation-local-fullness-reconstructed-eight-text-publication/v1",
        "mode": args.mode,
        "scope": "Exact original reviewed text-byte reconstruction and transport only; no new proof acceptance",
        "proofSourceCommit": PROOF_COMMIT,
        "proofRunId": PROOF_RUN_ID,
        "publicationBaseCommit": PUBLICATION_BASE,
        "acceptedEvidenceCommit": EVIDENCE_COMMIT,
        "acceptedBindingsSha256": BINDINGS_SHA256,
        "generatedDiffReviewSha256": OUTPUT_REVIEW_SHA256,
        "originalManifestCommit": MANIFEST_COMMIT,
        "originalManifestPath": MANIFEST_PATH,
        "originalManifestSha256": MANIFEST_SHA256,
        "acceptedGeneratedTimestamp": ACCEPTED_TIMESTAMP,
        "publisherSourceSha256": sha256(pathlib.Path(__file__).read_bytes()),
        "reconstructionSourceSha256": RECONSTRUCTION_SOURCE_SHA256,
        "selected": [], "uploaded": [],
        "permittedWrite": "Only POST /repos/gexahedron/unit-vector-flows-lean/git/blobs with encoding=utf-8",
        "noLeanRun": True,
        "excluded": ["Opaque archives", "Binary or compiled data", "Private artifacts or credentials",
                     "New proof acceptance", "Tree/ref/status/PR updates"],
    }
    phase = "preflight"
    try:
        if args.mode == "publish":
            require(os.environ.get("GITHUB_ACTIONS") == "true" and
                    os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
                    os.environ.get("GITHUB_REF") == BRANCH_REF and
                    os.environ.get("GITHUB_EVENT_NAME") == "push",
                    "Publish is restricted to the exact dedicated repository/branch/event")
            controller = os.environ.get("GITHUB_SHA", "")
            require(re.fullmatch("[0-9a-f]{40}", controller) is not None, "Invalid controller source commit")
            runner_temp = pathlib.Path(os.environ.get("RUNNER_TEMP", ""))
            require(runner_temp.is_absolute() and runner_temp.is_dir() and
                    args.output_root.resolve() == (runner_temp / OUTPUT_DIRECTORY_NAME).resolve() and
                    args.reconstruction_source.resolve() == (runner_temp / RECONSTRUCTION_SOURCE_NAME).resolve() and
                    args.receipt.resolve() == (runner_temp / RECEIPT_DIRECTORY_NAME / "transport-receipt.json").resolve(),
                    "Unexpected runner reconstruction/publication paths")
            receipt["controllerCommit"] = controller
        phase = "independently-verify-reconstruction-source-receipt-and-all-eight-files"
        outputs, reconstruction_receipt_sha = checked_reconstruction(args.output_root, args.reconstruction_source)
        receipt["reconstructionReceiptSha256"] = reconstruction_receipt_sha
        receipt["selected"] = [dict(spec) for spec, _ in outputs]
        receipt["allEightOriginalByteIdentitiesVerifiedBeforeAnyPost"] = True
        receipt["status"] = "eight-original-reviewed-text-outputs-verified"
        checkpoint_receipt(args.receipt, receipt)
        if args.mode == "publish":
            # Token lookup occurs only after all eight bytestrings and provenance
            # bindings have been independently checked by this wrapper.
            token = os.environ.get("GITHUB_TOKEN", "")
            require(bool(token) and "\n" not in token and "\r" not in token, "Missing runner token")
            for spec, text in outputs:
                phase = "create-exact-reviewed-text-blob-" + spec["path"]
                returned = create_text_blob(token, spec, text)
                receipt["uploaded"].append({**spec, "returnedGitBlobSha1": returned, "encoding": "utf-8"})
                receipt["status"] = "confirmed-" + str(len(receipt["uploaded"])) + "-of-eight-text-blobs"
                checkpoint_receipt(args.receipt, receipt)
        receipt["status"] = ("eight-original-reviewed-text-blobs-verified" if args.mode == "publish"
                             else "eight-original-reviewed-text-files-locally-verified")
        checkpoint_receipt(args.receipt, receipt)
        return 0
    except Exception as error:
        receipt["status"] = "stopped-without-final-transport-acceptance"
        receipt["stoppedPhase"] = phase
        receipt["errorType"] = type(error).__name__
        receipt["error"] = str(error) if isinstance(error, PublicationError) else "Non-sensitive failure diagnostic"
        try:
            checkpoint_receipt(args.receipt, receipt)
        except Exception:
            # checkpoint_receipt prints the complete receipt before attempting
            # file writes; its already-printed confirmed responses are retained.
            print("CONTINUATION_RECONSTRUCTION_RECEIPT_FILE_UNAVAILABLE", flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
