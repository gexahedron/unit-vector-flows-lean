#!/usr/bin/env python3
"""Extract sixty exact historical compiler families; never run Lean or write Git."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tarfile
import zipfile

import transport
import stream_json_tables

require = transport.require
TRANSPORT_SHA = "f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440"
READER_SHA = "4161c2ecba5b5a3cdae2d7c71c6bc5c8fc11c4c0ec4bb56d22c36efe8b0caeec"
FRONTIER = "6cd8610538004cdf96442a2357af2f4a3b40f5c7"
FRONTIER_SHA = "332d81b4add502ca8fd107f4a631aa0dbeb621b20815631f2b4045fb1b3f95d7"
BASELINE = "02e2027187df5898920b8972789cc7ccd62eace2"
SOURCE = "dc0622104da5c7c87f05c5b869f4b43d0650fbe2"
UNION_COUNT = 921
RECORDS = "98a1601720d78ea4840fb1fe7885560b5afcf614"
RECORDS_SHA = "0c358c178ca24eabf642c775aa298c302cbb195eaf38ba64650ac66ccb5661fd"
EXTENSION = "4cf4f2ac150e198976e73b881cffed4a5eabfe4a"
EXTENSION_SHA = "3bf880dc43994715f7fe97623a9e43a01cb5cda38462c2c5fb1115d974cad590"
PACKAGE_SOURCES = "724dbbf7700bb4d5cf1aaa540a864ebd031a3bc4"
PACKAGE_SOURCES_SHA = "bc997f1f12bb72f21a63c0562f5c08888bbc455baa42b91b792255d3fe45748c"
CONFIGS = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
CHECKPOINT = {
    "artifact": 16065025729, "run": 47827148250, "bytes": 1041862870,
    "zip_sha256": "190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8",
    "helper": "bf30ba2383dc7f624148f861c7e22d18ffd1a4ff",
    "proof": "3f8e92f3e27edf3357334fc02b6495330cfaf463",
    "tar_sha256": "eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef",
    "tar_bytes": 1011783439,
    "inventory_sha256": "5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216",
    "inventory_bytes": 30078125, "files": 26629, "modules": 3202,
    "regular_member_bytes": 3141594368,
}
TRANSFER_ONLY = ("Original-byte transport only. No Lean execution, cache installation, declaration "
                 "audit or theorem acceptance. Every consumer must requalify its actual source, "
                 "configuration, compiler, dependency inputs and all selected output bodies.")

class ReadOnlyGithub(transport.Github):
    def call(self, path, payload=None, missing_ok=False):
        require(payload is None, "This extractor forbids every GitHub write")
        return super().call(path, payload=None, missing_ok=missing_ok)

def checked_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON object key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(data)

def write(path, value):
    save(path, transport.canonical(value))

def stream_copy(source, output, limit, api=None):
    count, digest, tail = 0, hashlib.sha256(), b""
    for block in iter(lambda: source.read(1024 * 1024), b""):
        count += len(block)
        require(count <= limit, "Stream exceeds its exact selected bound")
        if api is not None:
            api.scan(tail + block)
            tail = block[-8192:]
        digest.update(block)
        if output is not None:
            output.write(block)
    return {"bytes": count, "sha256": digest.hexdigest()}

def part_id(path):
    require(isinstance(path, str) and "/lib/lean/" in path, "Unrecognized original artifact path")
    relative = path.split("/lib/lean/", 1)[1]
    transport.safe_name(relative)
    for suffix in transport.SUFFIXES:
        if relative.endswith(suffix):
            return relative[:-len(suffix)].replace("/", "."), suffix
    raise transport.Rejected("Unknown compiler companion suffix")

def input_id(path):
    if "/lib/lean/" in path:
        module, suffix = part_id(path)
        return "artifact:" + module + suffix
    if path.endswith(".lean"):
        for marker, prefix in (("/JainFirst/", "JainFirst."), ("/Mathlib/", "Mathlib."),
                               ("/TauCeti/", "TauCeti.")):
            if marker in path:
                return "source:" + prefix + path.rsplit(marker, 1)[1][:-5].replace("/", ".")
        raise transport.Rejected("Unrecognized original source path")
    name = Path(path).name
    require(name in CONFIGS, "Unrecognized original configuration input")
    return "config:" + name

def check_spec(spec, frontier, records, extension, package_sources):
    require(set(spec) == {"schema", "repository", "source_commit", "frontier_blob",
        "frontier_sha256", "baseline_blob", "baseline_sha256", "compiler_sha256",
        "checkpoint", "original_receipt_provider", "configurations", "modules",
        "selected_checkpoint_members", "acceptance", "extra_input_boundaries",
        "expected_original_input_union_count", "record_review_blob", "record_review_sha256",
        "existing_extension_blob", "existing_extension_sha256", "package_source_review_blob",
        "package_source_review_sha256"}, "Transfer specification fields differ")
    require(spec["schema"] == "jain-0d075-compact-certified-sixty-family-transfer/v1" and
            spec["repository"] == transport.REPO and spec["source_commit"] == SOURCE,
            "Transfer identity differs")
    require(spec["frontier_blob"] == FRONTIER and spec["frontier_sha256"] == FRONTIER_SHA and
            spec["baseline_blob"] == BASELINE and spec["baseline_sha256"] == transport.REQUIREMENTS and
            spec["compiler_sha256"] == transport.COMPILER and spec["configurations"] == CONFIGS and
            spec["checkpoint"] == CHECKPOINT and spec["record_review_blob"] == RECORDS and
            spec["record_review_sha256"] == RECORDS_SHA and
            spec["existing_extension_blob"] == EXTENSION and
            spec["existing_extension_sha256"] == EXTENSION_SHA and
            spec["package_source_review_blob"] == PACKAGE_SOURCES and
            spec["package_source_review_sha256"] == PACKAGE_SOURCES_SHA,
            "Pinned provenance differs")
    prior = spec["original_receipt_provider"]
    require(prior == {"artifact": 16033766630, "run": 47754854023, "bytes": 32855829,
            "zip_sha256": "bd3ddc66500c0f7429e1c29c294154cb04abb93e0790bc245b0fa7dcffac129a",
            "manifest_sha256": "61702f806b56178f3d6cda36e7387cfaa09b8717c1715d3325b5fec3c6dc4eda",
            "manifest_candidate_complete": False,
            "author_record_requalification_sha256": RECORDS_SHA},
            "Prior original-receipt review identity differs")
    require(records["status"] == "original-record-source-import-output-closure-passed" and
            records["source_commit"] == SOURCE and records["compiler_sha256"] == transport.COMPILER and
            records["frontier_sha256"] == FRONTIER_SHA and
            records["baseline_requirements_sha256"] == transport.REQUIREMENTS and
            records["existing22_extension_sha256"] == EXTENSION_SHA and
            records["original_checkpoint_inventory_sha256"] == CHECKPOINT["inventory_sha256"] and
            records["input_mismatches"] == [] and records["output_hash_conflicts"] == [] and
            records["recipe_mismatches"] == [], "Reviewed original-record scope differs")
    require(set(spec["modules"]) == set(frontier["additional_sources"]) == set(records["modules"]) and
            len(spec["modules"]) == 60, "Selected sixty modules differ")
    require(package_sources["status"] == "all-four-source-bodies-match-records" and
            package_sources["record_qualification_sha256"] == RECORDS_SHA and
            set(package_sources["sources"]) == set(records["new_external_boundaries"]),
            "Pinned package-source review differs")
    extra = "JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero"
    require(set(spec["extra_input_boundaries"]) == {extra} | set(records["new_external_boundaries"]) and
            len(records["new_external_boundaries"]) == 4, "Additional input boundaries differ")
    old_extra = extension["additional_modules"][extra]
    require(spec["extra_input_boundaries"][extra] == {key: old_extra[key] for key in
            ("source_sha256", "expected_artifacts", "receipt_sha256")},
            "Qualified additional project input differs")
    for module, row in records["new_external_boundaries"].items():
        require(spec["extra_input_boundaries"][module] == {
            "source_sha256": row["source_sha256"],
            "expected_artifacts": {suffix: value["sha256"] for suffix, value in row["artifacts"].items()},
            "external_inventory_sha256": records["new_external_inventory_sha256"]} and
            package_sources["sources"][module]["sha256"] == row["source_sha256"],
            "Recorded package boundary differs")
    require(spec["expected_original_input_union_count"] == UNION_COUNT,
            "Exact original input count differs")
    wanted = set()
    for module, row in spec["modules"].items():
        original = records["modules"][module]
        header = frontier["additional_sources"][module]
        require(row["source_sha256"] == original["source_sha256"] == header["source_sha256"] and
                row["source_git_blob"] == original["source_git_blob"] == header["git_blob"] and
                row["direct_imports"] == [{"module": name} for name in original["current_direct_imports"]] and
                set(original["current_direct_imports"]) == {entry["module"] for entry in header["imports"]} and
                row["expected_artifacts"] == original["expected_artifacts"] and
                row["original_command"] == original["original_command"] and
                row["warningAsError"] == original["warningAsError"],
                "Reviewed source/import/record inventory differs")
        require(set(row["expected_artifacts"]) == set(transport.SUFFIXES), "Six-part inventory differs")
        for label in ("receipt", "log"):
            require(row[label] == {**original[label + "_identity"],
                    "checkpoint_member": original[label + "_member"]}, "Original record locator differs")
            member = row[label]["checkpoint_member"]
            transport.safe_name(member)
            require(spec["selected_checkpoint_members"].get(member) == original[label + "_identity"],
                    "Selected receipt/log identity differs")
            wanted.add(member)
        stem = "unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/")
        require(stem == original["artifact_member_stem"], "Original output namespace differs")
        for suffix, digest in row["expected_artifacts"].items():
            require(spec["selected_checkpoint_members"].get(stem + suffix) ==
                    original["artifact_identities"][suffix] and
                    original["artifact_identities"][suffix]["sha256"] == digest,
                    "Selected original output identity differs")
            wanted.add(stem + suffix)
    require(len(wanted) == 480 and wanted == set(spec["selected_checkpoint_members"]),
            "Selected member inventory differs")


def read_inventory(path, modules):
    result = {}
    counts = {}
    with path.open("r", encoding="utf8") as source:
        reader = stream_json_tables.Reader(source)
        for key in reader.keys():
            if key in ("accepted_modules", "files"):
                rows, count = {}, 0
                for name in reader.keys():
                    value = reader.value()
                    count += 1
                    if key == "files" or name in modules:
                        rows[name] = value
                result[key], counts[key] = rows, count
            else:
                result[key] = reader.value()
        reader.finish()
    require(counts == {"accepted_modules": CHECKPOINT["modules"], "files": CHECKPOINT["files"]},
            "Full original inventory counts differ")
    require(result["schema"] == "jain-transferable-project-checkpoint/v1" and
            result["repository"] == transport.REPO and result["uncompressed_bytes"] ==
            CHECKPOINT["regular_member_bytes"], "Original checkpoint schema differs")
    marker = result["producer_marker"]
    require(marker["compiler_sha256"] == transport.COMPILER and
            marker["source_commit"] == CHECKPOINT["proof"] and
            marker["run_id"] == str(CHECKPOINT["run"]), "Original producer marker differs")
    require(result["export"]["run_id"] == str(CHECKPOINT["run"]) and
            result["export"]["head_sha"] == CHECKPOINT["helper"], "Original export provenance differs")
    require(set(result["accepted_modules"]) == set(modules), "Selected original receipt inventory differs")
    for name, row in result["files"].items():
        transport.safe_name(name)
        require(set(row) == {"bytes", "sha256"} and isinstance(row["bytes"], int) and
                0 <= row["bytes"] <= 96 * 1024 * 1024 and
                transport.HEX64.fullmatch(row["sha256"]), "Original inventory entry differs")
    return result

class CountedStream:
    def __init__(self, source):
        self.source, self.count, self.digest = source, 0, hashlib.sha256()
    def read(self, size=-1):
        require(0 <= size <= 1024 * 1024, "Unbounded archive read requested")
        data = self.source.read(size)
        self.count += len(data)
        require(self.count <= 4 * 1024 ** 3, "Expanded checkpoint TAR exceeds bound")
        self.digest.update(data)
        return data

def extract_checkpoint(api, spec, checkpoint_zip, work, evidence):
    original = evidence / "original/checkpoint"
    original.mkdir(parents=True)
    compressed = work / "project-checkpoint.tar.gz"
    with zipfile.ZipFile(checkpoint_zip) as archive:
        require(sorted(archive.namelist()) ==
                ["archive.json", "inventory.json", "project-checkpoint.tar.gz"] and
                len(archive.infolist()) == 3 and all(not x.is_dir() for x in archive.infolist()),
                "Checkpoint ZIP member inventory differs")
        require(archive.getinfo("inventory.json").file_size == CHECKPOINT["inventory_bytes"] and
                archive.getinfo("project-checkpoint.tar.gz").file_size == CHECKPOINT["tar_bytes"] and
                archive.getinfo("archive.json").file_size <= 16384, "ZIP member sizes differ")
        with archive.open("inventory.json") as source, (original / "inventory.json").open("xb") as out:
            record = stream_copy(source, out, CHECKPOINT["inventory_bytes"], api)
        require(record == {"bytes": CHECKPOINT["inventory_bytes"],
                           "sha256": CHECKPOINT["inventory_sha256"]}, "Original inventory bytes differ")
        raw = archive.read("archive.json")
        api.scan(raw)
        envelope = checked_json(raw)
        require(envelope["schema"] == "jain-project-checkpoint-archive/v1" and
                envelope["archive_bytes"] == CHECKPOINT["tar_bytes"] and
                envelope["archive_sha256"] == CHECKPOINT["tar_sha256"] and
                envelope["inventory_sha256"] == CHECKPOINT["inventory_sha256"] and
                envelope["export_run_id"] == str(CHECKPOINT["run"]) and
                envelope["files"] == CHECKPOINT["files"] and envelope["modules"] ==
                CHECKPOINT["modules"], "Original archive envelope differs")
        save(original / "archive.json", raw)
        with archive.open("project-checkpoint.tar.gz") as source, compressed.open("xb") as out:
            record = stream_copy(source, out, CHECKPOINT["tar_bytes"])
        require(record == {"bytes": CHECKPOINT["tar_bytes"], "sha256": CHECKPOINT["tar_sha256"]},
                "Original compressed checkpoint differs")
    inventory = read_inventory(original / "inventory.json", spec["modules"])
    for module, row in spec["modules"].items():
        require(inventory["accepted_modules"][module]["receipt"] == row["receipt"]["checkpoint_member"],
                "Original receipt locator differs")
    require(all(inventory["files"].get(name) == row for name, row in
                spec["selected_checkpoint_members"].items()), "Original selected inventory differs")
    seen, selected, regular_bytes = set(), {}, 0
    with gzip.open(compressed, "rb") as raw:
        counted = CountedStream(raw)
        with tarfile.open(fileobj=counted, mode="r|") as archive:
            for member in archive:
                name = member.name
                transport.safe_name(name)
                require(name not in seen and member.isfile() and len(seen) <= CHECKPOINT["files"],
                        "Duplicate, excessive or non-regular checkpoint member")
                seen.add(name)
                expected = ({"bytes": CHECKPOINT["inventory_bytes"],
                             "sha256": CHECKPOINT["inventory_sha256"]} if name == "inventory.json"
                            else inventory["files"].get(name))
                require(expected is not None and member.size == expected["bytes"],
                        "Unlisted checkpoint member or size mismatch")
                regular_bytes += member.size
                if name not in spec["selected_checkpoint_members"] and name != "inventory.json":
                    continue
                source = archive.extractfile(member)
                require(source is not None, "Unreadable original member")
                if name == "inventory.json":
                    with source:
                        observed = stream_copy(source, None, expected["bytes"], api)
                else:
                    destination = original / "subset" / transport.safe_name(name)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    with source, destination.open("xb") as out:
                        observed = stream_copy(source, out, expected["bytes"], api)
                    selected[name] = observed
                require(observed == expected, "Selected original body differs")
        # Consume trailing TAR padding and the entire gzip stream, including its footer.
        while counted.read(1024 * 1024):
            pass
    require(seen == set(inventory["files"]) | {"inventory.json"} and
            selected == spec["selected_checkpoint_members"], "Original archive inventory incomplete")
    require(regular_bytes == CHECKPOINT["regular_member_bytes"] + CHECKPOINT["inventory_bytes"],
            "Original regular-byte count differs")
    return inventory, {"raw_tar_bytes": counted.count, "raw_tar_sha256": counted.digest.hexdigest(),
        "complete_gzip_footer_checked": True, "full_member_inventory_checked": len(seen),
        "selected_original_bodies_rehashed": len(selected), "selected_member_digests": selected}

def qualify_records(spec, inventory, baseline, evidence):
    parts = {**baseline["expected_artifacts"],
             **{m: row["expected_artifacts"] for m, row in spec["extra_input_boundaries"].items()},
             **{m: row["expected_artifacts"] for m, row in spec["modules"].items()}}
    source_hash = {m: row["source_sha256"] for m, row in baseline["selected_modules"].items()}
    source_hash.update({m: row["source_sha256"] for m, row in baseline["external_boundaries"].items()})
    source_hash.update({m: row["source_sha256"] for m, row in spec["modules"].items()})
    source_hash.update({m: row["source_sha256"] for m, row in spec["extra_input_boundaries"].items()})
    require(not set(spec["extra_input_boundaries"]) & (set(baseline["selected_modules"]) | set(spec["modules"])),
            "Additional input boundary overlaps another origin")
    require(not set(spec["modules"]) & set(baseline["selected_modules"]), "Extension overlaps baseline")
    original = evidence / "original/checkpoint/subset"
    union, records = {}, {}
    for module, row in sorted(spec["modules"].items()):
        receipt_path = original / row["receipt"]["checkpoint_member"]
        log_path = original / row["log"]["checkpoint_member"]
        require(transport.digest_file(receipt_path) == row["receipt"]["sha256"] and
                transport.digest_file(log_path) == row["log"]["sha256"], "Retained original record changed")
        receipt = checked_json(receipt_path.read_bytes())
        require(receipt["module"] == module and receipt["exit_code"] == 0 and
                receipt["stable"] is True and receipt["all_six_artifacts"] is True,
                "Original compile record did not pass")
        require(receipt["source_and_imports_before"] == receipt["source_and_imports_after"] ==
                inventory["accepted_modules"][module]["source_and_imports"], "Original input stability differs")
        require(receipt["compilerDistribution"]["lean_binary_sha256"] == transport.COMPILER and
                receipt["compilerDistribution"]["release"] == "v4.36.0" and
                receipt["packageOptions"] == [] and receipt["packageConfiguration"] == {} and
                isinstance(receipt["warningAsError"], bool), "Original compiler/options differ")
        require(receipt["command"] == row["original_command"] and
                receipt["warningAsError"] == row["warningAsError"],
                "Exact original command recipe differs")
        require(receipt["log_sha256"] == row["log"]["sha256"], "Original compiler log differs")
        observed = {}
        for path, digest in receipt["source_and_imports_before"].items():
            name = input_id(path)
            require(name not in observed and (name not in union or union[name] == digest),
                    "Original normalized input conflicts")
            observed[name] = digest
            union[name] = digest
        expected = {"source:" + module: row["source_sha256"],
                    **{"config:" + name: digest for name, digest in CONFIGS.items()}}
        for imported in row["direct_imports"]:
            name = imported["module"]
            require(name in parts and name in source_hash, "Import outside qualified hash closure")
            expected["source:" + name] = source_hash[name]
            expected.update({"artifact:" + name + suffix: digest for suffix, digest in parts[name].items()})
        require(observed == expected, "Original source/config/import hash closure differs")
        output = {}
        for path, digest in receipt["artifacts"].items():
            matches = [s for s in transport.SUFFIXES if path.endswith("/" + module.replace(".", "/") + s)]
            require(len(matches) == 1 and matches[0] not in output, "Original output path is ambiguous")
            output[matches[0]] = digest
        require(output == row["expected_artifacts"], "Original output family differs")
        records[module] = {"receipt_sha256": row["receipt"]["sha256"],
            "log_sha256": row["log"]["sha256"], "source_sha256": row["source_sha256"],
            "warningAsError": receipt["warningAsError"], "original_command": receipt["command"],
            "normalized_original_inputs": observed,
            "original_output_paths": receipt["artifacts"], "expected_artifacts": output}
    require(len(records) == 60 and len(union) == UNION_COUNT, "Closed original-record inventory differs")
    return {"modules": records, "original_input_union": union,
            "baseline_project_modules": len(baseline["selected_modules"]),
            "baseline_parts": sum(len(x) for x in baseline["expected_artifacts"].values()),
            "extension_modules": 60, "extension_parts": 360,
            "additional_input_boundaries": spec["extra_input_boundaries"]}

def package(api, evidence, bundle):
    bundle.mkdir()
    files = {}
    paths = sorted(p for p in evidence.rglob("*") if p.is_file())
    require(all(not p.is_symlink() for p in evidence.rglob("*")), "Evidence contains a symbolic link")
    for path in paths:
        name = path.relative_to(evidence).as_posix()
        transport.safe_name(name)
        with path.open("rb") as source:
            files[name] = stream_copy(source, None, 96 * 1024 * 1024, api)
    write(evidence / "member-inventory.json", {"schema": "jain-exact-subset-members/v1",
        "scope": "This index omits itself; every listed file contains exact recorded bytes.",
        "files": files})
    paths.append(evidence / "member-inventory.json")
    target = bundle / "evidence.tar.gz"
    with target.open("xb") as output, gzip.GzipFile(filename="", mode="wb", fileobj=output,
                                                   compresslevel=6, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for path in sorted(paths):
                before = path.stat()
                name = path.relative_to(evidence).as_posix()
                if name in files:
                    require(before.st_size == files[name]["bytes"] and
                            transport.digest_file(path) == files[name]["sha256"], "Package input changed")
                info = tarfile.TarInfo("evidence/" + name)
                info.size, info.mode, info.mtime = before.st_size, 0o644, 0
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                with path.open("rb") as source:
                    archive.addfile(info, source)
                after = path.stat()
                require((before.st_size, before.st_mtime_ns, before.st_ino) ==
                        (after.st_size, after.st_mtime_ns, after.st_ino), "Package member changed")
    digest = transport.digest_file(target)
    save(bundle / "evidence.sha256", (digest + "  evidence.tar.gz\n").encode("ascii"))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    require(transport.digest_file(Path(transport.__file__)) == TRANSPORT_SHA and
            transport.digest_file(Path(stream_json_tables.__file__)) == READER_SHA,
            "Reviewed transport/stream-reader changed")
    require(os.environ.get("GITHUB_REPOSITORY") == transport.REPO and
            os.environ.get("GITHUB_REF") == "refs/heads/codex/compact-certified-sixty-families-0d075",
            "Extractor run scope differs")
    api = ReadOnlyGithub(os.environ.pop("GH_TOKEN", ""))
    args.work.mkdir()
    evidence = args.work / "evidence"
    evidence.mkdir()
    raw_spec = args.spec.read_bytes()
    spec = checked_json(raw_spec)
    save(evidence / "transfer-spec.json", raw_spec)
    for name, path in (("extract.py", Path(__file__)), ("transport.py", Path(transport.__file__)),
                       ("stream_json_tables.py", Path(stream_json_tables.__file__))):
        save(evidence / "executed-helper" / name, path.read_bytes())
    phase, status, failure = "authenticate-specification", "failed", None
    try:
        frontier_raw, baseline_raw = api.blob(FRONTIER), api.blob(BASELINE)
        records_raw, extension_raw = api.blob(RECORDS), api.blob(EXTENSION)
        package_sources_raw = api.blob(PACKAGE_SOURCES)
        require(transport.sha256(frontier_raw) == FRONTIER_SHA and
                transport.sha256(baseline_raw) == transport.REQUIREMENTS and
                transport.sha256(records_raw) == RECORDS_SHA and
                transport.sha256(extension_raw) == EXTENSION_SHA and
                transport.sha256(package_sources_raw) == PACKAGE_SOURCES_SHA,
                "Reviewed hash maps differ")
        frontier, baseline = checked_json(frontier_raw), checked_json(baseline_raw)
        records, extension = checked_json(records_raw), checked_json(extension_raw)
        package_sources = checked_json(package_sources_raw)
        check_spec(spec, frontier, records, extension, package_sources)
        save(evidence / "reviewed-frontier.json", frontier_raw)
        save(evidence / "exact-baseline-requirements.json", baseline_raw)
        save(evidence / "reviewed-original-records.json", records_raw)
        save(evidence / "existing-cohort-extension.json", extension_raw)
        save(evidence / "package-source-review.json", package_sources_raw)
        phase = "verify-frozen-source-and-configuration"
        for module, row in sorted(spec["modules"].items()):
            path = module.replace(".", "/") + ".lean"
            data = api.source(SOURCE, path)
            require(transport.sha256(data) == row["source_sha256"] and
                    transport.blob_ids(data)["git_blob_sha1"] == row["source_git_blob"],
                    "Frozen source bytes differ")
            save(evidence / "proof-source" / path, data)
        for name, digest in CONFIGS.items():
            data = api.source(SOURCE, name)
            require(transport.sha256(data) == digest, "Frozen project configuration differs")
            save(evidence / "proof-source" / name, data)
        phase = "download-authenticate-original-checkpoint"
        checkpoint_zip = args.work / "checkpoint.zip"
        provider = api.download(CHECKPOINT, checkpoint_zip)
        write(evidence / "provider.json", provider)
        phase = "extract-exact-original-families"
        inventory, transfer = extract_checkpoint(api, spec, checkpoint_zip, args.work, evidence)
        phase = "reconcile-original-receipt-source-import-output-records"
        records = qualify_records(spec, inventory, baseline, evidence)
        write(evidence / "record-reconciliation.json", records)
        write(evidence / "transfer-verification.json", transfer)
        status = "selected-original-families-physically-authenticated"
    except Exception as error:
        failure = {"type": type(error).__name__,
                   "reason": str(error) if isinstance(error, transport.Rejected) else "See failing phase"}
        print("Exact family extraction stopped in " + phase + " with " + type(error).__name__,
              file=sys.stderr)
    write(evidence / "status.json", {"schema": "jain-0d075-exact-family-extraction/v1",
        "status": status, "phase": phase, "failure": failure, "scope": TRANSFER_ONLY,
        "source_commit": SOURCE, "checkpoint": CHECKPOINT,
        "compiler_invoked": False, "cache_installed": False, "git_writes": False,
        "producer": {key: os.environ.get(key) for key in
                     ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}})
    package(api, evidence, args.work / "bundle")
    print(json.dumps({"status": status, "compiler_invoked": False,
                      "artifact_directory": str(args.work / "bundle")}))
    return 0 if failure is None else 1

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except transport.Rejected as error:
        print("Exact family extraction rejected: " + str(error), file=sys.stderr)
        raise SystemExit(1)
