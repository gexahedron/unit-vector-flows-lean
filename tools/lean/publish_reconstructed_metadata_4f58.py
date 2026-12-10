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
MANIFEST_COMMIT = "dc843544a2b29f92c0fc627d0e3ffac6cebd46ad"
MANIFEST_PATH = "docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-12c.json"
MANIFEST_SHA256 = "da2325c383a44a3a09cacf4956f7edf3382a0d5dda46a2f44775de58d08aaa2f"
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
PROOF_RUN_ID = 48451753075
PUBLICATION_BASE = "12c328d9fde7d002071c04dbacc8672493899ad8"
EVIDENCE_COMMIT = "37b6f1dc37b45c40869763fcede233fb9658f439"
BINDINGS_SHA256 = "ef8875189b117f2f3afd9a62e6c3aabf840ce0a1a49ff0b77a32b9471c25793a"
OUTPUT_REVIEW_SHA256 = "215f89552ea7966c85b46f920e761967579e3c157e19d82f14814951c614746c"
ACCEPTED_TIMESTAMP = "2026-12-10T06:33:53.151150+00:00"
RECONSTRUCTION_SOURCE_NAME = "reconstruct_reviewed_metadata_4f58.py"
RECONSTRUCTION_SOURCE_SHA256 = "db25e705d789c2950891bc1df29abb7bd8895f5d889f732fa2ff6c68314dd074"
RECONSTRUCTION_SOURCE_BYTES = 25946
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
        "bytes": 1970306,
        "sha256": "aec0a20338cb2645e9a7a1c01fc17980e58b9791dc261d68dc2874acd20a3bb2",
        "gitBlobSha1": "822dd07e8df996410ce233ef62a9165780ddd054"
    },
    {
        "path": "blueprint/atomic/catalogue.json",
        "bytes": 3182517,
        "sha256": "8375602d41e00872072983cda2fe529b5120ad59d3756a69b873f46149f462b7",
        "gitBlobSha1": "47b763da7d30e6d867c0b6d001681af0dc4fb496"
    },
    {
        "path": "blueprint/atomic/manifest.json",
        "bytes": 518151,
        "sha256": "a5753f1265c4704821470a6fffb17cc69207856a119adb4150120ff780398875",
        "gitBlobSha1": "86ef8fce4d6dc837d6e1641a78e2fec1cf6a4ffc"
    },
    {
        "path": "blueprint/evidence/complete-source-audit.json",
        "bytes": 4272107,
        "sha256": "a5b264d746693606c56da25c02da5bc20909d7f1bda11a6c92d75d9839be14e9",
        "gitBlobSha1": "37bea65c2e3b130cb5ad0102296c0e6415a14402"
    },
    {
        "path": "blueprint/README.md",
        "bytes": 70988,
        "sha256": "c7a0c0c4a6e3e9dc97248b771f21b2b3b93e062e07fd1279d7b056857718eebb",
        "gitBlobSha1": "512b50c676801be39c654f42020076794b98e418"
    },
    {
        "path": "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
        "bytes": 3076,
        "sha256": "7fd19016796a08cba0664a24e3399873782b835bebf9cb193158cc36781dfbd4",
        "gitBlobSha1": "a5e33568e8a327e1eb6c8bdda1cc2c8693e5147f"
    },
    {
        "path": "blueprint/index.html",
        "bytes": 4411338,
        "sha256": "ebcdf7ed4ef7046f03d2651b00a8a7c302f50d8515f6ebf5bd1ecd7b2a2d4a69",
        "gitBlobSha1": "fdb6c14c8f0b9ed020ea713e31cba8734cc8d70c"
    },
    {
        "path": "blueprint/dependency_graph.svg",
        "bytes": 1656389,
        "sha256": "24bcaee27eb8a098f5bafb80cd3a55c07ed01f135c3fc647b4eff10cd5527952",
        "gitBlobSha1": "e4231bad6c1fb4c4565e9afdd998189d80cb2bd5"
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
