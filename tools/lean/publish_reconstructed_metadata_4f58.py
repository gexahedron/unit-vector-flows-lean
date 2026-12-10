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
MANIFEST_COMMIT = "d1af58f24a2b94a18fef8be4e561bca948743879"
MANIFEST_PATH = "docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-82ac107a.json"
MANIFEST_SHA256 = "0c078007f701a32892f711f26d3e36867cfa17bdc7c01d7830906946ad26a082"
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
PROOF_RUN_ID = 48451753075
PUBLICATION_BASE = "82ac107abaf37ef4eb8740863f12d5bd90cf1bfd"
EVIDENCE_COMMIT = "1ed91b41400cd07a04413e5bd3bd5220a058a57e"
BINDINGS_SHA256 = "6faf00c336bf15937e7e9e4738ceecff6c7361d00b30c9a6b073582ec27c8b7a"
OUTPUT_REVIEW_SHA256 = "a1cf6c4bfeb30542ff8d944e0848dbf23f9ac7149744730c4ab2c7135022379d"
ACCEPTED_TIMESTAMP = "2026-12-10T08:41:58.691497+00:00"
RECONSTRUCTION_SOURCE_NAME = "reconstruct_reviewed_metadata_4f58.py"
RECONSTRUCTION_SOURCE_SHA256 = "16b60bb6f9ef1782cff045fdce58f996e4ac06577fe23e931070e695ffb9890f"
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
        "bytes": 1918630,
        "sha256": "47b5742d464ea8e9c49d048f1bd3688333e4213757728c83bb381d92eca952c8",
        "gitBlobSha1": "cb5c0409cf799ba416f2411483d7c294b5ee421e"
    },
    {
        "path": "blueprint/atomic/catalogue.json",
        "bytes": 3193726,
        "sha256": "c0c65c9ae972a485691b5211efde84caa63323d6ad8926abb0ab79f2355e1be2",
        "gitBlobSha1": "f3198efcb6bb3c1039878b3ea02c5b38a84f0e1e"
    },
    {
        "path": "blueprint/atomic/manifest.json",
        "bytes": 521339,
        "sha256": "bcf8cd2cb6bf2d3c65da2f731bd932d181be2047643542f78329553bfa1947bf",
        "gitBlobSha1": "8fadae82c32074da4aa47d78e0ae6008a88dae9b"
    },
    {
        "path": "blueprint/evidence/complete-source-audit.json",
        "bytes": 4312673,
        "sha256": "a93401e59571b3602d1e46de626c887ca3142eb1c826f1f04deeac0c56c826b5",
        "gitBlobSha1": "48e78cfda5f2e7471d85859c541b3420dfb74e98"
    },
    {
        "path": "blueprint/README.md",
        "bytes": 70729,
        "sha256": "61dab280e64d5207d6cf946e3f15bdcf196f3c2cc710f39d1c3fce9e22631007",
        "gitBlobSha1": "bc7fd51def10216898171c53406f7233a881ba2a"
    },
    {
        "path": "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
        "bytes": 3076,
        "sha256": "73ce688368cc467a466db4335fe861f63b2e6d6e1a5fbdde7cf20211a76874fc",
        "gitBlobSha1": "82d502b3c94fca59993af3e6c0fa64a592e9ea0f"
    },
    {
        "path": "blueprint/index.html",
        "bytes": 4282005,
        "sha256": "c12f0eb9423a094249782ef120b8d7f37dc2979fbaaebd82076f8667986d85e9",
        "gitBlobSha1": "78d254c191004fbe8b92577da4d813f8d33c2d37"
    },
    {
        "path": "blueprint/dependency_graph.svg",
        "bytes": 1589167,
        "sha256": "cc54244715b461d7a59c8da39744e74971f4d9584b174283d584bd11674f1e6f",
        "gitBlobSha1": "efb1c32e9922faf4e4cb15fa765ce930d17ff00f"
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
