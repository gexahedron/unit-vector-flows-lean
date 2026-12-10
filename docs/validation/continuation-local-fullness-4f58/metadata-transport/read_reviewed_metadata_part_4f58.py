#!/usr/bin/env python3
"""Read bounded plain-text slices of the exact pinned metadata transport parts.

No network, credential, Git operation or acceptance decision is performed.
`plan` verifies all eight complete outputs before writing a local upload plan.
`read` rechecks the selected complete part against the pinned manifest on every
invocation, then returns one at-most-32-KiB independently valid UTF-8 slice.
The caller can join the indexed strings and submit the unchanged full text via
the structured create_blob tool; the returned Git identity must match the plan.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import pathlib


SOURCE = pathlib.Path(__file__).resolve().with_name("publish_continuation_metadata_text_4f58.py")
spec = importlib.util.spec_from_file_location("metadata_text_transport", SOURCE)
transport = importlib.util.module_from_spec(spec)
spec.loader.exec_module(transport)
SLICE_BYTES = 32 * 1024


def encoded(value) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def utf16_units(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def slices(raw: bytes) -> list[tuple[dict, str]]:
    result = []
    start = 0
    while start < len(raw):
        end = min(start + SLICE_BYTES, len(raw))
        if end < len(raw):
            while raw[end] & 0xC0 == 0x80:
                end -= 1
        piece = raw[start:end]
        text = piece.decode("utf-8")
        result.append(({
            "index": len(result) + 1,
            "startByte": start,
            "endByte": end,
            "bytes": len(piece),
            "utf16Units": utf16_units(text),
            "sha256": transport.sha256(piece),
        }, text))
        start = end
    transport.require(b"".join(text.encode("utf-8") for _, text in result) == raw,
                      "Bounded slicing changed exact reviewed bytes")
    return result


def load_manifest(root: pathlib.Path) -> dict:
    raw = transport.local_text_get(root, transport.MANIFEST_PATH, transport.MAX_MANIFEST_BYTES)
    return transport.checked_manifest(raw)


def numbered_parts(manifest: dict) -> list[dict]:
    result = []
    for record in manifest["files"]:
        for part in record["parts"]:
            result.append({"index": len(result) + 1, "outputPath": record["path"], **part})
    return result


def checked_part(root: pathlib.Path, part: dict) -> tuple[bytes, list[tuple[dict, str]]]:
    raw = transport.local_text_get(root, part["path"], part["bytes"])
    transport.verified_text(raw, part, transport.MAX_PART_BYTES)
    return raw, slices(raw)


def plan(root: pathlib.Path, output: pathlib.Path) -> None:
    transport.require(not output.exists(), "Refusing to overwrite an existing upload plan")
    manifest = load_manifest(root)
    transport.checked_outputs(manifest, lambda path, maximum:
                              transport.local_text_get(root, path, maximum))
    parts = []
    for part in numbered_parts(manifest):
        raw, chunks = checked_part(root, part)
        parts.append({**part, "utf16Units": utf16_units(raw.decode("utf-8")),
                      "slices": [record for record, _ in chunks]})
    result = {
        "schema": "continuation-reviewed-metadata-bounded-local-upload-plan/v1",
        "scope": "Local text transfer plan only; no mathematical acceptance or remote writes",
        "manifestSha256": transport.MANIFEST_SHA256,
        "manifestBytes": transport.MANIFEST_BYTES,
        "generatedDiffReviewSha256": manifest["generatedDiffReviewSha256"],
        "acceptedBindingsSha256": manifest["acceptedBindingsSha256"],
        "acceptedEvidenceCommit": manifest["acceptedEvidenceCommit"],
        "publicationBaseCommit": manifest["publicationBaseCommit"],
        "readerSha256": transport.sha256(pathlib.Path(__file__).read_bytes()),
        "publisherSha256": transport.sha256(SOURCE.read_bytes()),
        "partLimitBytes": transport.MAX_PART_BYTES,
        "sliceLimitBytes": SLICE_BYTES,
        "allEightJoinedOutputsVerified": True,
        "parts": parts,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    raw = encoded(result)
    with output.open("xb") as stream:
        stream.write(raw)
    print(json.dumps({"result": "bounded-local-plan-created", "parts": len(parts),
                      "slices": sum(len(part["slices"]) for part in parts),
                      "bytes": sum(part["bytes"] for part in parts),
                      "planSha256": transport.sha256(raw), "planBytes": len(raw),
                      "remoteWrites": 0}))


def read(root: pathlib.Path, part_index: int, slice_index: int) -> None:
    manifest = load_manifest(root)
    parts = numbered_parts(manifest)
    transport.require(1 <= part_index <= len(parts), "Invalid reviewed part index")
    part = parts[part_index - 1]
    raw, chunks = checked_part(root, part)
    transport.require(1 <= slice_index <= len(chunks), "Invalid bounded slice index")
    chunk, text = chunks[slice_index - 1]
    response = {
        "schema": "continuation-reviewed-metadata-bounded-local-read/v1",
        "manifestSha256": transport.MANIFEST_SHA256,
        "readerSha256": transport.sha256(pathlib.Path(__file__).read_bytes()),
        "publisherSha256": transport.sha256(SOURCE.read_bytes()),
        "part": {**part, "utf16Units": utf16_units(raw.decode("utf-8"))},
        "sliceCount": len(chunks),
        "slice": chunk,
        "text": text,
    }
    # JSON encoding is only the tool response envelope; no base64 or binary is used.
    print(json.dumps(response, ensure_ascii=False))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("plan", "read"))
    parser.add_argument("--root", required=True, type=pathlib.Path)
    parser.add_argument("--output", type=pathlib.Path)
    parser.add_argument("--part-index", type=int)
    parser.add_argument("--slice-index", type=int)
    args = parser.parse_args()
    if args.mode == "plan":
        transport.require(args.output is not None and args.part_index is None and args.slice_index is None,
                          "Plan requires only an output path")
        plan(args.root, args.output)
    else:
        transport.require(args.output is None and args.part_index is not None and args.slice_index is not None,
                          "Read requires only a part and slice index")
        read(args.root, args.part_index, args.slice_index)


if __name__ == "__main__":
    main()
