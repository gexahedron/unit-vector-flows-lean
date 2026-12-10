#!/usr/bin/env python3
"""Publish only the exact data blobs pinned by an independently reviewed manifest.

This template cannot run until the packer fills PIN and PATHS. No extraction,
build, tree, commit, ref, status update or mathematical acceptance occurs.
"""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile
import urllib.request
import zlib

REPO = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPO + "/git/blobs"
PROOF = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
ACTIVATION = "refs/heads/astra/energy-final-blobs-publish-f3f9"
PIN = {'bytes': 45127, 'sha256': '1d5349eb5a8cff866cd04f723e25427af86783df699f234e4ea02f9ef1865868', 'git_blob_sha1': '851a0eb803eb7f90156c8661ed60f634326bfdef'}
PATHS = ('README.md', 'blueprint/atomic/catalogue.json', 'blueprint/dependency_graph.svg', 'blueprint/evidence/complete-source-audit.json', 'blueprint/index.html', 'blueprint/math-references.json', 'blueprint/milestones.json', 'docs/validation/cylindrical-continuation-energy-f3f9/README.md', 'docs/validation/cylindrical-continuation-energy-f3f9/actual-exported-contract-review-a28.json', 'docs/validation/cylindrical-continuation-energy-f3f9/final-integration-review-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/historical-main4dd/README.md', 'docs/validation/cylindrical-continuation-energy-f3f9/historical-main4dd/validation-README.md', 'docs/validation/cylindrical-continuation-energy-f3f9/integration-input-review-extension-d9f7836.json', 'docs/validation/cylindrical-continuation-energy-f3f9/main21-peer-source-transfer.json', 'docs/validation/cylindrical-continuation-energy-f3f9/main21-peer-text-transfer.json', 'docs/validation/cylindrical-continuation-energy-f3f9/main616-complete-preparation-inputs.json.gz', 'docs/validation/cylindrical-continuation-energy-f3f9/main616-open-preparation-inputs.json.gz', 'docs/validation/cylindrical-continuation-energy-f3f9/metadata-promotion-receipt-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/metadata-promotion-receipt-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-durable-restoration-61607.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-main21-preparation-checkpoint.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-open-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-open-main21ca.log', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-open-preparation-61607.log', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-preparation-61607.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-preparation-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-promoted-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-promoted-main21ca.log', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-promoted-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/normal-blueprint-promoted-main4dd.log', 'docs/validation/cylindrical-continuation-energy-f3f9/open-generated-baseline-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/open-generated-baseline-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/post-build-integration-review-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/promotion-input-pin-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/promotion-input-pin-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/promotion-source-review-generic-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/publication-inventory-a28.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/audit-review/audit-review-index.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/audit-review/audit.log.gz', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/audit-review/complete-definition-bodies.jsonl.gz', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/audit-review/complete-types.jsonl.gz', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/audit-review/required-public-types.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/generated-definition-analysis.py', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/generated-definition-review.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/original-authentication.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/provider-artifacts.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/provider-jobs.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/provider-run.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/source-build-inventory.json', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/tool-0.stderr', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/tool-0.stdout', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/tool-1.stderr', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/tool-1.stdout', 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/verification-report.json', 'docs/validation/cylindrical-continuation-energy-f3f9/shared-publication-manifest-main21ca.json', 'docs/validation/cylindrical-continuation-energy-f3f9/shared-publication-manifest-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/transport-tools/owned-evidence-copy-main4dd.json', 'docs/validation/cylindrical-continuation-energy-f3f9/transport-tools/transport-96k-delta-review.json', 'docs/validation/cylindrical-continuation-energy-f3f9/transport-tools/transport-source-checks.json', 'docs/validation/cylindrical-continuation-energy-f3f9/transport-tools/transport-source-delta-review.json', 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf', 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex')
CHUNK = 96 * 1024
MAX_FILES, MAX_CHUNKS = 64, 512
MAX_FILE, MAX_TOTAL, MAX_MANIFEST = 16 * 1024**2, 128 * 1024**2, 128 * 1024
TOKEN = None


class Failure(Exception):
    pass


def need(ok, reason):
    if not ok:
        raise Failure(reason)


def describe(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest(),
    }


def check(data, pin):
    need(describe(data) == {k: pin[k] for k in ("bytes", "sha256", "git_blob_sha1")},
         "Exact byte/hash descriptor mismatch")


def validate_pin(pin, maximum, empty=False):
    need(isinstance(pin, dict), "Missing content pin")
    need(type(pin.get("bytes")) is int and
         (0 if empty else 1) <= pin["bytes"] <= maximum, "Byte count outside bound")
    for field, length in (("sha256", 64), ("git_blob_sha1", 40)):
        need(isinstance(pin.get(field), str) and
             re.fullmatch("[0-9a-f]{" + str(length) + "}", pin[field]) is not None,
             "Invalid content hash pin")


def allowed_path(path):
    if not isinstance(path, str) or not re.fullmatch(r"[A-Za-z0-9_./-]{1,400}", path):
        return False
    pp = PurePosixPath(path)
    if path.startswith("/") or str(pp) != path or ".." in pp.parts:
        return False
    fixed = {
        "README.md",
        "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/math-references.json",
        "blueprint/evidence/complete-source-audit.json",
        "blueprint/index.html", "blueprint/dependency_graph.svg",
        "blueprint/dependency_graph.dot", "blueprint/bundled.html", "blueprint/archived.html",
        "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
        "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
    }
    return (path in fixed or
            (path.startswith("docs/validation/cylindrical-continuation-energy-f3f9/") and
             pp.suffix in {".json", ".jsonl", ".md", ".txt", ".log", ".gz", ".stdout",
                           ".stderr", ".py", ".yml", ".yaml", ".html", ".svg", ".pdf", ".tex"}) or
            (path.startswith("blueprint/evidence/cylindrical-continuation-energy-f3f9") and
             pp.suffix == ".json"))


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())


def api(blob=None, body=None):
    need((body is None and isinstance(blob, str) and
          re.fullmatch(r"[0-9a-f]{40}", blob) is not None) or
         (body is not None and blob is None), "Disallowed API operation")
    if body is not None:
        need(isinstance(body, bytes) and len(body) <= 24 * 1024**2, "POST exceeds bound")
    headers = {"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "energy-reviewed-data-publisher-f3f9"}
    if body is not None:
        headers["Content-Type"] = "application/json"
    request = urllib.request.Request(API + ("/" + blob if body is None else ""),
        data=body, headers=headers, method="GET" if body is None else "POST")
    with OPENER.open(request, timeout=60) as response:
        need(response.status == (200 if body is None else 201), "Unexpected API status")
        raw = response.read(512 * 1024 + 1)
    need(len(raw) <= 512 * 1024, "API response exceeds bound")
    result = json.loads(raw, object_pairs_hook=unique_object)
    need(isinstance(result, dict), "Expected API object")
    return result


def fetch_blob(pin):
    validate_pin(pin, max(CHUNK, MAX_MANIFEST))
    result = api(blob=pin["git_blob_sha1"])
    need(result.get("sha") == pin["git_blob_sha1"] and
         result.get("size") == pin["bytes"] and result.get("encoding") == "base64" and
         result.get("url") == API + "/" + pin["git_blob_sha1"], "Fetched blob identity mismatch")
    content = result.get("content")
    need(isinstance(content, str) and len(content) <= 384 * 1024, "Encoded blob exceeds bound")
    data = base64.b64decode("".join(content.split()), validate=True)
    check(data, pin)
    return data


def validate_manifest(manifest):
    need(isinstance(manifest, dict) and
         manifest.get("schema") == "energy-reviewed-file-blob-manifest-f3f9/v1" and
         manifest.get("repository") == REPO and manifest.get("proof_source_commit") == PROOF and
         manifest.get("chunk_bytes") == CHUNK, "Manifest scope mismatch")
    need(isinstance(manifest.get("review_base_commit"), str) and
         re.fullmatch(r"[0-9a-f]{40}", manifest["review_base_commit"]) is not None,
         "Invalid review base commit")
    files = manifest.get("files")
    need(isinstance(files, list) and 1 <= len(files) <= MAX_FILES, "File count outside bound")
    paths = [item.get("path") for item in files]
    need(paths == list(PATHS) and paths == sorted(set(paths)) and
         all(allowed_path(path) for path in paths), "Closed output allowlist mismatch")
    output_total = compressed_total = references = 0
    unique = {}
    output_pins = {}
    for item in files:
        validate_pin(item, MAX_FILE, empty=True)
        output_key = item["git_blob_sha1"]
        output_pin = {k: item[k] for k in ("bytes", "sha256", "git_blob_sha1")}
        need(output_key not in output_pins or output_pins[output_key] == output_pin,
             "Conflicting repeated output blob identity")
        output_pins[output_key] = output_pin
        packed = item.get("gzip")
        validate_pin(packed, MAX_FILE + 65536)
        need(packed.get("format") == "gzip-single-member", "Unsupported compression")
        chunks = packed.get("chunks")
        need(isinstance(chunks, list) and 1 <= len(chunks) <= MAX_CHUNKS,
             "Chunk count outside bound")
        need([c.get("index") for c in chunks] == list(range(len(chunks))),
             "Chunk order mismatch")
        for index, chunk in enumerate(chunks):
            validate_pin(chunk, CHUNK)
            need(index == len(chunks) - 1 or chunk["bytes"] == CHUNK, "Nonfinal chunk size")
            key = chunk["git_blob_sha1"]
            pin = {k: chunk[k] for k in ("bytes", "sha256", "git_blob_sha1")}
            need(key not in unique or unique[key] == pin, "Conflicting repeated chunk pin")
            unique[key] = pin
        need(sum(c["bytes"] for c in chunks) == packed["bytes"], "Compressed size mismatch")
        output_total += item["bytes"]
        compressed_total += packed["bytes"]
        references += len(chunks)
    need(output_total <= MAX_TOTAL and compressed_total <= MAX_TOTAL + MAX_FILES * 65536 and
         references <= MAX_CHUNKS, "Aggregate manifest bounds exceeded")
    totals = {"files": len(files), "output_bytes": output_total, "compressed_bytes": compressed_total,
              "chunk_references": references, "distinct_chunk_blobs": len(unique),
              "distinct_chunk_bytes": sum(c["bytes"] for c in unique.values())}
    need(manifest.get("totals") == totals, "Manifest totals mismatch")
    return files


def reconstruct(item, cache):
    chunks = []
    for pin in item["gzip"]["chunks"]:
        key = pin["git_blob_sha1"]
        if key not in cache:
            cache[key] = fetch_blob(pin)
        check(cache[key], pin)
        chunks.append(cache[key])
    packed = b"".join(chunks)
    check(packed, item["gzip"])
    decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
    data = decoder.decompress(packed, item["bytes"] + 1)
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
         "Truncated, concatenated or oversized gzip")
    check(data, item)
    return data


def publish(data, pin):
    check(data, pin)
    body = json.dumps({"encoding": "base64", "content": base64.b64encode(data).decode("ascii")},
                      separators=(",", ":")).encode("ascii")
    # This POST is the only remote mutation. It is never automatically retried.
    result = api(body=body)
    need(result.get("sha") == pin["git_blob_sha1"] and
         result.get("url") == API + "/" + pin["git_blob_sha1"], "Created blob identity mismatch")


def main():
    global TOKEN
    validate_pin(PIN, MAX_MANIFEST)
    need(PATHS, "Inactive template: missing exact output paths")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_REF") == ACTIVATION and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Publisher activation mismatch")
    TOKEN = os.environ.pop("GITHUB_TOKEN", "")
    need(bool(TOKEN), "Missing workflow token")
    manifest = json.loads(fetch_blob(PIN), object_pairs_hook=unique_object)
    files = validate_manifest(manifest)
    receipts, published = [], set()
    with tempfile.TemporaryDirectory(prefix="energy-reviewed-blobs-", dir="/tmp") as directory:
        cache = {}
        # Every output is validated before the first POST; paths are annotations,
        # while private temporary filenames are fixed numeric indices.
        for index, item in enumerate(files):
            (Path(directory) / str(index)).write_bytes(reconstruct(item, cache))
        del cache
        for index, item in enumerate(files):
            data = (Path(directory) / str(index)).read_bytes()
            check(data, item)
            repeated = item["git_blob_sha1"] in published
            if not repeated:
                publish(data, item)
                published.add(item["git_blob_sha1"])
            receipt = {k: item[k] for k in ("path", "bytes", "sha256", "git_blob_sha1")}
            receipt["same_blob_already_created_in_this_run"] = repeated
            receipts.append(receipt)
            print("ENERGY_REVIEWED_FILE_BLOB " +
                  json.dumps(receipt, sort_keys=True, separators=(",", ":")), flush=True)
    result = {"schema": "energy-reviewed-file-blob-publication-f3f9/v1",
              "status": "all-fixed-manifest-output-blobs-created", "manifest": PIN,
              "repository": REPO, "proof_source_commit": PROOF,
              "publisher_run_id": os.environ.get("GITHUB_RUN_ID"),
              "publisher_commit": os.environ.get("GITHUB_SHA"), "files": receipts,
              "post_count": len(published), "tree_commit_or_ref_changes": False,
              "new_mathematical_acceptance": False}
    print("ENERGY_REVIEWED_BLOBS_RECEIPT " +
          json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        message = str(error) if isinstance(error, Failure) else type(error).__name__
        print("ENERGY_REVIEWED_BLOBS_FAILURE " + json.dumps({"error": message}), file=sys.stderr)
        sys.exit(1)
