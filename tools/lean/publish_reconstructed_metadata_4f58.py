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
MANIFEST_COMMIT = "e634c37ecdb44bb6329e16ed3810554dd75d84cf"
MANIFEST_PATH = "docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-606.json"
MANIFEST_SHA256 = "495b787f38bab92943a1faa891172250233b5746f7878373e9f76c0653c85aa0"
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
PROOF_RUN_ID = 48451753075
PUBLICATION_BASE = "6065574c66934524c0000a56478c4b00d0681364"
EVIDENCE_COMMIT = "212c54507e93e3f9f79ecd32b473e8351435fa50"
BINDINGS_SHA256 = "429471867e9f2727a7864429b6a98b82b61f34189ddb9feb512d8c3b966ed0b5"
OUTPUT_REVIEW_SHA256 = "3ae2f67e8a02fd10e624bd86ff8629a07891e87c0da0ca46498b00246d5c80a2"
ACCEPTED_TIMESTAMP = "2026-12-10T04:33:14.019783+00:00"
RECONSTRUCTION_SOURCE_NAME = "reconstruct_reviewed_metadata_4f58.py"
RECONSTRUCTION_SOURCE_SHA256 = "51fdd174714aca0d02cc671db30365e2799951fa1707135daba565279ef3acf5"
RECONSTRUCTION_SOURCE_BYTES = 25401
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
        "bytes": 1979272,
        "sha256": "b3994419b861f6c23fbcd6d753397bae96635b295e3f5a9f35af2a0a6cfe1bba",
        "gitBlobSha1": "8f529723f5fb51e622237d5a6e7ec4f5900fd238"
    },
    {
        "path": "blueprint/atomic/catalogue.json",
        "bytes": 3174278,
        "sha256": "c75d7d8061c3904965eed2488af2ee12ef9a0452c9d3382491d8e7dfb2072e9a",
        "gitBlobSha1": "9820c53b9a329466b18e7ef9b108c23f4279085e"
    },
    {
        "path": "blueprint/atomic/manifest.json",
        "bytes": 517056,
        "sha256": "0f5a338ac8366e028bda6b88eccee6b48e42ec16b4f98b39335bd8c55b199c91",
        "gitBlobSha1": "33a1a264ff3f01e10acec8b94dda8bc3937cd251"
    },
    {
        "path": "blueprint/evidence/complete-source-audit.json",
        "bytes": 4241196,
        "sha256": "b593c7daab989e00e6369069cf6cf396af40ef659c256d1441a8178b5833f9eb",
        "gitBlobSha1": "7f599d0345b2e093a4a4b5ce211cbd718dc7df71"
    },
    {
        "path": "blueprint/README.md",
        "bytes": 70461,
        "sha256": "5d0afe8636132004ff0827c32ed8c619a08e3a43fb11d3e652b39de0aa17d552",
        "gitBlobSha1": "4cc917e4c5a8954ee2be1573e8daab5b4e355942"
    },
    {
        "path": "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
        "bytes": 3076,
        "sha256": "807ffcf7aff0d87eb1c31e22b83ed7e5df2e18c79cbb31adaef563e24e9a02e0",
        "gitBlobSha1": "4c2885586755ffb1f91f82fd372d501ac00e7ccd"
    },
    {
        "path": "blueprint/index.html",
        "bytes": 4475575,
        "sha256": "f01582b7e56246a886afc661b94350364751277d0c1b29ed90583405cf9b280f",
        "gitBlobSha1": "d1b60df4f66544f8f323c2e0d5e4e77a3d641595"
    },
    {
        "path": "blueprint/dependency_graph.svg",
        "bytes": 1711042,
        "sha256": "c9b2b33b219e06d87d776904afaf8394018b56c3e77a2081e6e526c28f56e911",
        "gitBlobSha1": "1680fd1402f801f0e8db694c11993dcfd6f8c868"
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
