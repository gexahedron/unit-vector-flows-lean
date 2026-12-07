#!/usr/bin/env python3
"""Bounded transport of inherited dependencies for isolated local diagnostics only."""
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

from ci_common import BASE, BUILD, REPO, METADATA, SCRIPTS, SPEC, SOURCE_HEAD, BINARY_SHA
from ci_common import guard, require, sha, write_json
from export_checkpoint import regular

REQUEST_SHA = "35353a8429956d78bf564d30dd14ff4e2639f0cad17d1cd23dbd05e64e4a6455"
TAU_REVISION = "aa3cfad1274c06cff25f2b58848498b3c3f68d0f"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
OUT = BASE / "relative-homotopy-local-dependencies"
MAX_FILES = 5000
MAX_UNCOMPRESSED_BYTES = 1_000_000_000
MAX_TAR_BYTES = 480_000_000
# With at most 32 upload files, reserve 1 MB for ZIP headers and stored-deflate overhead.
MAX_UPLOAD_INPUT_BYTES = 499_000_000
MAX_METADATA_BYTES = 80_000_000


class CappedWriter:
    def __init__(self, stream):
        self.stream = stream
        self.count = 0

    def write(self, data):
        require(self.count + len(data) <= MAX_TAR_BYTES, "Dependency tar exceeds 480 MB")
        count = self.stream.write(data)
        self.count += count
        return count

    def flush(self):
        self.stream.flush()


def main():
    guard()
    request_path = SCRIPTS / "local-dependency-request.json"
    require(sha(request_path) == REQUEST_SHA, "Exact diagnostic dependency request changed")
    request = json.loads(request_path.read_text())
    requested = request["requested_modules"]
    require(requested == sorted(set(requested)) and len(requested) == 395
            and sum(m.startswith("JainFirst.") for m in requested) == 327
            and sum(m.startswith("TauCeti.") for m in requested) == 68
            and all(re.fullmatch(r"(JainFirst|TauCeti)(\.[A-Za-z0-9_]+)+", m) for m in requested),
            "Only the 395 pinned public dependency modules may be transported")
    pin = SPEC["checkpoint"]
    producer_path = METADATA / "inventory.json"
    require(sha(producer_path) == pin["inventory_sha256"], "Original producer inventory changed")
    producer = json.loads(producer_path.read_text())
    require(len(producer["files"]) == pin["file_count"]
            and len(producer["accepted_modules"]) == pin["module_count"],
            "Original checkpoint inventory counts changed")
    adoption = json.loads((BUILD / "checkpoint-adoption.json").read_text())
    require(adoption["archive_sha256"] == pin["archive_sha256"]
            and adoption["inventory_sha256"] == pin["inventory_sha256"]
            and adoption["tar_sha256"] == pin["tar_sha256"]
            and adoption["files_verified"] == pin["file_count"], "Checkpoint was not fully authenticated")
    boot = BUILD / "ci-bootstrap"
    provenance = json.loads((boot / "provenance.json").read_text())
    require(provenance["status"] == "ready" and provenance["all_six_external_parts"] is True
            and provenance["sources_and_configurations_unchanged"] is True
            and provenance["external_proof_build_fallback"] is False
            and provenance["compiler"]["lean_sha256"] == BINARY_SHA
            and provenance["packages"]["TauCeti"]["revision"] == TAU_REVISION
            and provenance["packages"]["TauCeti"]["head"] == TAU_REVISION
            and provenance["ci"]["GITHUB_RUN_ID"] == os.environ["GITHUB_RUN_ID"],
            "Official external bootstrap provenance is not ready for this run")
    external_path = boot / "external-artifacts.json"
    require(sha(external_path) == provenance["external_artifact_inventory_sha256"],
            "Official external artifact inventory changed")
    external = json.loads(external_path.read_text())
    before = json.loads((boot / "source-config-before.json").read_text())
    after = json.loads((boot / "source-config-after.json").read_text())
    require(before == after, "Official source/configuration snapshots changed")
    require(not OUT.exists(), "Refuse to overwrite any diagnostic dependency export")
    OUT.mkdir()
    selected, modules, missing = {}, {}, {}

    def select(path, expected=None):
        regular(path)
        relative = path.relative_to(BASE).as_posix()
        row = {"bytes": path.stat().st_size, "sha256": sha(path)}
        require(expected is None or row == expected, "Pinned file bytes differ: " + relative)
        require(relative not in selected or selected[relative] == row, "Export input changed")
        selected[relative] = row
        require(len(selected) <= MAX_FILES
                and sum(v["bytes"] for v in selected.values()) <= MAX_UNCOMPRESSED_BYTES,
                "Uncompressed diagnostic dependency export exceeds bounds")
        return relative, row

    def original(path):
        relative = path.relative_to(BASE).as_posix()
        require(relative in producer["files"], "File absent from authenticated original inventory")
        return select(path, producer["files"][relative])

    for module in requested:
        relative = Path(*module.split("."))
        if module.startswith("JainFirst."):
            if module not in producer["accepted_modules"]:
                missing[module] = "not present in original authenticated producer inventory"
                continue
            receipt_path = BUILD / "receipts" / (module + ".json")
            require(producer["accepted_modules"][module]["receipt"]
                    == receipt_path.relative_to(BASE).as_posix(), "Unexpected producer receipt location")
            original(receipt_path)
            receipt = json.loads(receipt_path.read_text())
            require(receipt["module"] == module and receipt["exit_code"] == 0
                    and receipt["stable"] is True and receipt["all_six_artifacts"] is True
                    and receipt["source_and_imports_before"] == receipt["source_and_imports_after"]
                    and receipt["compilerDistribution"]["lean_binary_sha256"] == BINARY_SHA,
                    "Producer receipt is not a stable successful exact-compiler record")
            source = (REPO / relative).with_suffix(".lean")
            source_hash = sha(source)
            if receipt["source_and_imports_after"].get(str(source)) != source_hash:
                missing[module] = "current source differs from authenticated producer source"
                # Preserve the authenticated receipt as diagnostic evidence, but no outputs.
                continue
            require(before.get(str(source)) == source_hash, "Current source missing from bootstrap snapshot")
            stem = REPO / ".lake/build/lib/lean" / relative
            outputs = [Path(str(stem) + suffix) for suffix in PARTS]
            require(set(receipt["artifacts"]) == set(map(str, outputs)), "Unexpected producer output set")
            for path in outputs:
                name, row = original(path)
                require(row["sha256"] == receipt["artifacts"][str(path)], "Receipt/output hash differs")
            log = BUILD / "logs" / (module + ".log")
            _, log_row = original(log)
            require(log_row["sha256"] == receipt["log_sha256"], "Producer compiler log changed")
            if "memoryRetry" in receipt:
                history = receipt["memoryRetry"]["history"]
                require(set(history) == {"receipt", "log"}, "Unexpected original retry-history fields")
                for item in history.values():
                    path = Path(item["path"])
                    require(path.is_relative_to(BUILD / "receipts/history"), "Retry history escapes own cache")
                    _, row = original(path)
                    require(row["sha256"] == item["sha256"], "Original retry history changed")
            source_name, source_row = select(source)
            modules[module] = {"kind": "authenticated-project-checkpoint",
                               "source": source_name, "source_sha256": source_row["sha256"],
                               "receipt": receipt_path.relative_to(BASE).as_posix(),
                               "warningAsError": receipt["warningAsError"]}
        else:
            require(module in external, "Requested TauCeti module missing from official bootstrap")
            entry = external[module]
            root = REPO / ".lake/packages/TauCeti"
            source = (root / relative).with_suffix(".lean")
            source_hash = sha(source)
            require(source_hash == entry["source_sha256"] == before.get(str(source)),
                    "Exact TauCeti source identity changed")
            require(set(entry["artifacts"]) == set(PARTS), "Incomplete official TauCeti output parts")
            stem = root / ".lake/build/lib/lean" / relative
            for suffix in PARTS:
                path = Path(str(stem) + suffix)
                item = entry["artifacts"][suffix]
                require(item["path"] == str(path), "Unexpected official TauCeti artifact location")
                select(path, {"bytes": item["bytes"], "sha256": item["sha256"]})
            source_name, source_row = select(source)
            modules[module] = {"kind": "official-pinned-TauCeti-cache",
                               "source": source_name, "source_sha256": source_row["sha256"],
                               "revision": TAU_REVISION}
    require(modules, "No requested dependency artifacts were available")
    for root in (REPO, REPO / ".lake/packages/TauCeti"):
        for name in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            path = root / name
            if path.is_file():
                require(before.get(str(path)) == sha(path), "Pinned package configuration changed")
                select(path)

    metadata_sources = {
        "producer-inventory.json": producer_path,
        "producer-provider.json": METADATA / "provider.json",
        "producer-run.json": METADATA / "provider-run.json",
        "producer-archive.json": METADATA / "archive.json",
        "checkpoint-adoption.json": BUILD / "checkpoint-adoption.json",
        "restored-marker.json": BUILD / "ci-cache-pin.json",
        "external-bootstrap.json": boot / "provenance.json",
        "external-artifacts.json": external_path,
        "source-config-before.json": boot / "source-config-before.json",
        "source-config-after.json": boot / "source-config-after.json",
        "dependency-request.json": BUILD / "local-dependency-request.json"}
    metadata = {}
    for name, path in metadata_sources.items():
        regular(path)
        shutil.copyfile(path, OUT / name)
        metadata[name] = {"bytes": path.stat().st_size, "sha256": sha(path)}
        require(sha(OUT / name) == metadata[name]["sha256"], "Metadata copy changed")
    require(sum(v["bytes"] for v in metadata.values()) <= MAX_METADATA_BYTES,
            "Full dependency provenance metadata exceeds 80 MB")

    archive = OUT / "diagnostic-dependencies.tar.gz"
    with archive.open("xb") as stream:
        with gzip.GzipFile(filename="", mode="wb", fileobj=CappedWriter(stream),
                           compresslevel=3, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.GNU_FORMAT) as tar:
                for relative, row in sorted(selected.items()):
                    path = BASE / relative
                    regular(path)
                    require(path.stat().st_size == row["bytes"] and sha(path) == row["sha256"],
                            "Dependency input changed before packing")
                    info = tar.gettarinfo(str(path), arcname=relative)
                    require(info.isfile(), "Only regular dependency files may be packed")
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o644
                    with path.open("rb") as source:
                        tar.addfile(info, source)
    for relative, row in selected.items():
        regular(BASE / relative)
        require((BASE / relative).stat().st_size == row["bytes"]
                and sha(BASE / relative) == row["sha256"], "Dependency input changed during packing")
    for name, path in metadata_sources.items():
        require(sha(path) == metadata[name]["sha256"], "Provenance input changed during packing")
    guard()
    helper_head = subprocess.check_output(
        ["git", "-C", str(SCRIPTS.parents[2]), "rev-parse", "HEAD"], text=True).strip()
    manifest = {
        "schema": "relative-homotopy-local-dependency-transport/v1",
        "scope": "Transport only for isolated local diagnostics. Project import/source replay and inherited proof-kernel provenance remain unaudited locally. This artifact grants no proof or blueprint acceptance.",
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "helper_commit": helper_head, "proof_source_commit": SOURCE_HEAD,
        "compiler_sha256": BINARY_SHA, "original_checkpoint": pin,
        "requested_modules": requested, "complete": not missing, "missing_modules": missing,
        "modules": modules, "files": selected, "metadata_files": metadata,
        "file_count": len(selected), "uncompressed_bytes": sum(v["bytes"] for v in selected.values()),
        "archive_name": archive.name, "archive_bytes": archive.stat().st_size,
        "archive_sha256": sha(archive),
        "bounds": {"files": MAX_FILES, "uncompressed_bytes": MAX_UNCOMPRESSED_BYTES,
                   "tar_bytes": MAX_TAR_BYTES, "metadata_bytes": MAX_METADATA_BYTES,
                   "upload_input_bytes": MAX_UPLOAD_INPUT_BYTES, "provider_zip_bytes": 500_000_000}}
    write_json(OUT / "inventory.json", manifest)
    summary = {k: v for k, v in manifest.items()
               if k not in ("modules", "files", "metadata_files", "requested_modules")}
    summary.update(requested_count=len(requested), exported_module_count=len(modules),
                   inventory_sha256=sha(OUT / "inventory.json"))
    write_json(OUT / "summary.json", summary)
    upload_files = list(OUT.iterdir())
    require(len(upload_files) <= 32 and all(p.is_file() and not p.is_symlink() for p in upload_files)
            and sum(p.stat().st_size for p in upload_files) <= MAX_UPLOAD_INPUT_BYTES,
            "Final transport exceeds bounded provider ZIP input size")
    print("RELATIVE_HOMOTOPY_LOCAL_DEPENDENCY_TRANSPORT " + json.dumps(summary, sort_keys=True),
          flush=True)


if __name__ == "__main__":
    main()
