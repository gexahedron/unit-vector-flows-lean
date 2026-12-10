#!/usr/bin/env python3
"""Locally prepare exact-byte chunks and a closed manifest. No network or Git mutation."""
import argparse
import gzip
import io
import json
from pathlib import Path
import re
import runpy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--allowlist", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--review-base-commit", required=True)
    parser.add_argument("--review-label", required=True)
    args = parser.parse_args()
    template_path = Path(__file__).with_name("publish_reviewed_blobs.py.in")
    template = template_path.read_text()
    ns = runpy.run_path(str(template_path), run_name="inactive_transport_template")
    need, describe = ns["need"], ns["describe"]
    need(re.fullmatch(r"[0-9a-f]{40}", args.review_base_commit) is not None,
         "Expected immutable review base commit")
    need(0 < len(args.review_label) <= 256, "Invalid review label")
    repo = args.repo.resolve(strict=True)
    requested_out = args.output_dir.absolute()
    out = requested_out.resolve(strict=False)
    durable = Path("/workspace/scratch/f3f967baf236/repo/.lean-ci/energy-publication-bundle-f3f9")
    need(requested_out == out and
         all(not part.is_symlink() for part in (requested_out, *requested_out.parents)),
         "Output path or parent uses a symlink or noncanonical spelling")
    need(((out.is_relative_to(Path("/tmp")) and out != Path("/tmp")) or out == durable)
         and not out.exists(),
         "Output must be new, under /tmp or exactly the owned durable bundle directory")
    need(args.allowlist.stat().st_size <= 64 * 1024, "Allowlist exceeds bound")
    paths = json.loads(args.allowlist.read_bytes(), object_pairs_hook=ns["unique_object"])
    need(isinstance(paths, list) and 1 <= len(paths) <= ns["MAX_FILES"] and
         all(ns["allowed_path"](p) for p in paths) and len(set(paths)) == len(paths),
         "Invalid explicit final file allowlist")
    paths.sort()
    out.mkdir(parents=True)
    (out / "chunks").mkdir()
    files, chunks = [], {}
    total = 0
    for relative in paths:
        source = repo
        for part in Path(relative).parts:
            source = source / part
            need(not source.is_symlink(), "Source symlinks are forbidden")
        need(source.is_file() and source.resolve().is_relative_to(repo),
             "Source is not a regular repository file")
        before = source.stat()
        need(before.st_size <= ns["MAX_FILE"], "Source exceeds file bound")
        data = source.read_bytes()
        after = source.stat()
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
             (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
             "Source changed during preparation")
        total += len(data)
        need(total <= ns["MAX_TOTAL"], "Aggregate output bound exceeded")
        buffer = io.BytesIO()
        with gzip.GzipFile(fileobj=buffer, filename="", mode="wb", compresslevel=9, mtime=0) as stream:
            stream.write(data)
        packed = buffer.getvalue()
        need(len(packed) <= ns["MAX_FILE"] + 65536, "Compressed file exceeds bound")
        compressed = {"format": "gzip-single-member", **describe(packed), "chunks": []}
        for index, offset in enumerate(range(0, len(packed), ns["CHUNK"])):
            chunk = packed[offset:offset + ns["CHUNK"]]
            pin = describe(chunk)
            compressed["chunks"].append({"index": index, **pin})
            key = pin["git_blob_sha1"]
            if key not in chunks:
                name = "chunks/" + key + ".bin"
                (out / name).write_bytes(chunk)
                chunks[key] = {"local_file": name, **pin}
        files.append({"path": relative, **describe(data), "gzip": compressed})
    totals = {
        "files": len(files), "output_bytes": sum(f["bytes"] for f in files),
        "compressed_bytes": sum(f["gzip"]["bytes"] for f in files),
        "chunk_references": sum(len(f["gzip"]["chunks"]) for f in files),
        "distinct_chunk_blobs": len(chunks),
        "distinct_chunk_bytes": sum(c["bytes"] for c in chunks.values()),
    }
    manifest = {
        "schema": "energy-reviewed-file-blob-manifest-f3f9/v1",
        "repository": ns["REPO"], "proof_source_commit": ns["PROOF"],
        "review_base_commit": args.review_base_commit, "review_label": args.review_label,
        "chunk_bytes": ns["CHUNK"], "files": files, "totals": totals,
    }
    raw = (json.dumps(manifest, ensure_ascii=True, sort_keys=True, separators=(",", ":")) +
           "\n").encode("ascii")
    need(len(raw) <= ns["MAX_MANIFEST"], "Manifest exceeds bound")
    pin = describe(raw)
    configured = template.replace("{}  # MANIFEST_PIN", repr(pin))
    configured = configured.replace("()  # EXACT_OUTPUT_PATHS", repr(tuple(paths)))
    need("# MANIFEST_PIN" not in configured and "# EXACT_OUTPUT_PATHS" not in configured,
         "Unfilled publisher source pins")
    compile(configured, "fixed-reviewed-data-publisher", "exec")
    ns["validate_manifest"].__globals__["PATHS"] = tuple(paths)
    ns["validate_manifest"](manifest)
    # Reconstruct using the same bounded decoder and only existing local chunks.
    local_cache = {k: (out / value["local_file"]).read_bytes() for k, value in chunks.items()}
    for item in files:
        ns["check"](ns["reconstruct"](item, local_cache), item)
        ns["check"]((repo / item["path"]).read_bytes(), item)
    (out / "manifest.json").write_bytes(raw)
    publisher = configured.encode("utf-8")
    (out / "publish_reviewed_blobs.py").write_bytes(publisher)
    plan = {
        "schema": "energy-reviewed-file-blob-transport-preparation-f3f9/v1",
        "status": "prepared-locally-awaiting-independent-manifest-and-source-review",
        "source_root": str(repo), "review_base_commit": args.review_base_commit,
        "manifest": {"local_file": "manifest.json", **pin},
        "publisher": {"local_file": "publish_reviewed_blobs.py", **describe(publisher)},
        "template": describe(template_path.read_bytes()),
        "chunks": sorted(chunks.values(), key=lambda c: c["git_blob_sha1"]),
        "totals": totals, "max_chunk_raw_bytes": ns["CHUNK"],
        "max_chunk_base64_bytes": 4 * ((ns["CHUNK"] + 2) // 3),
        "local_lossless_reconstruction_passed": True,
        "actual_network_requests": 0, "payload_uploads": 0,
        "workflow_created": False, "workflow_activated": False,
        "new_mathematical_acceptance": False,
    }
    (out / "transport-plan.json").write_text(json.dumps(plan, ensure_ascii=True, indent=2) + "\n")
    print(json.dumps({"directory": str(out), "manifest": pin,
                      "publisher": describe(publisher), "totals": totals}, indent=2))


if __name__ == "__main__":
    main()
