#!/usr/bin/env python3
"""Transfer only extra compiled bytes for the pinned combined old cohort.

This program runs on a disposable hosted runner. It does not compile Lean,
install cache files, or establish mathematical acceptance. Consumers must bind
all retained local donors and external/builtin inputs before reusing outputs.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
ACTION = "ordinary-low-dimensional-compactification--boundary-interior-charts"
SCHEMA = "native-interior-d032-targeted-cache-transfer/v1"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PROOF_SOURCE = "653507215f907fd3bca795e79e83d4c6719d45c5"
PRODUCER_HEAD = "ef7f7cd697601be0dc69541ea4a6e9b239d5f9e6"
PRODUCER_WORKFLOW = "db45eef9e4b543beb605d7b8b5eefef52127bf04"
RUN = 47831765399
ARTIFACT = 16066917724
ZIP_BYTES = 1229317622
ZIP_SHA = "b9c0e78adce59583666252ee0e691048581b9145903b2897cf7c8686da0f672d"
TAR_BYTES = 1190621352
TAR_SHA = "d9ad49e039532857e4afae0b4cfd5ead82106b2ea4912687a06859a912084890"
INVENTORY_BYTES = 38694950
INVENTORY_SHA = "2a920c9c2892e0eaa0895ebc8a3f9edb141049f067e4d0d8b3de18a2b769f51f"
ARCHIVE_JSON_SHA = "1cd121dd0065fb379844e82eeecaf54fa764d91f778184535685ee22e6d9e13a"
UNCOMPRESSED_BYTES = 3695385548
MAX_PART_BYTES = 64 * 1024**2
# Repeated small receipt records make one manifest larger than the first
# tranche's 1MiB reserve. Leave 2MiB, then enforce the actual final 64MiB bound.
PART_RESERVE = 2 * 1024**2
MAX_PARTS = 40
MAX_CONTROL_BYTES = 32 * 1024**2
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z0-9_]+)*")
SHA = re.compile(r"[0-9a-f]{64}")
LIB_MEMBER = "unit-vector-flows-lean/.lake/build/lib/lean/"
PREVIOUS_RUN = 48351871373
PREVIOUS_HEAD = "ab51e47a13a69c559ec3d840c177962c724a9d50"
PREVIOUS_CONTROL_SHA = "ad36006b2db56a8830361caa73409edf9c4abdf8c60cbb922c4b1f4f233ba22b"
PREVIOUS_ENVELOPE_SHA = "791d33adf4a1d437482cd02865d32164482399f227d0f0b8dfa94f3fae80962e"
PREVIOUS_PACKED_SHA = "c08730a6d9dcda6916b7b41e1bcca5da2194d318b36ff55bb00293878ccceb53"
PREVIOUS_EXTRACTOR_SHA = "6e2a6654c02abb97142f7197124aa7e67c6664bc16a97be0f57ab5078db48a69"
PREVIOUS_TRANSPORT_SHA = "48960d38594d72bc7be0ed3624e62ea6d6dec492c0c87ab327279193b39a51e0"
PREVIOUS_INDEX_SHA = "9a8f91c5ac26e4f295af454fd7b591e6f36d3b3ee587530e57e60075654e6eee"
PREVIOUS_RECEIPT_SHA = "f9bad59b0782432624379da047ad63e3a7aadf78059909142536362c5b4a1671"
EXTRA_PLAN_SHA = "3de62e2926ff95a096d4d6abd9af0133a5e0e2f4b9d100bcf6f1a66876ebc0a9"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def object_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(name):
    path = PurePosixPath(name)
    return (not path.is_absolute() and ".." not in path.parts and
            path.as_posix() == name and "\\" not in name)


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True, timeout=120))


def write_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(data)


def validate_sources(control):
    require(set(control["configuration_sha256"]) == set(CONFIGS), "Unexpected root configuration scope")
    for name, expected in control["configuration_sha256"].items():
        require(sha(name) == expected, f"Current configuration differs: {name}")
    sources = control["project_sources_sha256"]
    for module, expected in sources.items():
        require(MODULE.fullmatch(module) is not None and SHA.fullmatch(expected) is not None,
                f"Invalid project source identity: {module}")
        require(sha(module.replace(".", "/") + ".lean") == expected,
                f"Current project source differs: {module}")
    require(set(control["cohort_modules"]) <= set(sources), "Cohort lacks current source identities")
    require(set(control["primary_modules"]) <= set(control["cohort_modules"]), "Primary module outside cohort")


def load_control(path):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 8192,
            "Invalid or oversized control envelope file")
    raw_envelope = path.read_bytes()
    require(len(raw_envelope) <= 8192, "Oversized control envelope")
    envelope = json.loads(raw_envelope)
    require(envelope["schema"] == "native-interior-d032-compressed-transfer-control/v1" and
            envelope["payload"] == "native-interior-cache-extra-d032.control.json.gz" and
            0 < envelope["uncompressed_bytes"] <= MAX_CONTROL_BYTES and
            0 < envelope["compressed_bytes"] <= MAX_CONTROL_BYTES,
            "Invalid bounded control envelope")
    packed_path = path.parent / envelope["payload"]
    require(packed_path.is_file() and not packed_path.is_symlink() and
            packed_path.stat().st_size == envelope["compressed_bytes"],
            "Compressed control file size or type differs")
    packed = packed_path.read_bytes()
    require(len(packed) == envelope["compressed_bytes"] and
            hashlib.sha256(packed).hexdigest() == envelope["compressed_sha256"],
            "Compressed control checksum differs")
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw = stream.read(envelope["uncompressed_bytes"] + 1)
    require(len(raw) == envelope["uncompressed_bytes"] and
            hashlib.sha256(raw).hexdigest() == envelope["uncompressed_sha256"],
            "Uncompressed control checksum or size differs")
    control = json.loads(raw)
    require(control["schema"] == SCHEMA and control["repository"] == REPOSITORY and
            control["action"] == ACTION and control["compiler_sha256"] == COMPILER,
            "Unexpected transfer control scope")
    require(control["acceptance"] == "dependency-candidate-transport-only", "Unexpected acceptance label")
    expected = {"run_id": RUN, "run_attempt": 1, "head_sha": PRODUCER_HEAD,
                "workflow_commit": PRODUCER_WORKFLOW, "proof_source": PROOF_SOURCE,
                "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA,
                "tar_bytes": TAR_BYTES, "tar_sha256": TAR_SHA,
                "inventory_bytes": INVENTORY_BYTES, "inventory_sha256": INVENTORY_SHA,
                "archive_json_sha256": ARCHIVE_JSON_SHA}
    require(control["provider"] == expected, "Transfer producer pins differ")
    require(len(control["primary_modules"]) == 455 and
            len(set(control["primary_modules"])) == 455, "Unexpected primary candidate set")
    require(isinstance(control["expected_parts"], int) and 1 <= control["expected_parts"] <= MAX_PARTS,
            "Expected transfer part count exceeds authorized bound")
    require(len(control["module_order"]) == len(set(control["module_order"])) and
            set(control["module_order"]) == set(control["cohort_modules"]), "Incomplete cohort order")
    for name, entry in control["selected_members"].items():
        require(canonical(name) and isinstance(entry["bytes"], int) and entry["bytes"] >= 0 and
                SHA.fullmatch(entry["sha256"]) is not None, f"Invalid selected member: {name}")
        require(entry["role"] in {"artifact", "receipt", "log", "retry-history", "producer-marker"},
                f"Unexpected transfer member role: {name}")
    validate_sources(control)
    return control, raw, raw_envelope, packed


def previous_tranche_metadata(control, check_provider=True):
    """Bind retained old bytes to the first reviewed and received tranche.

    This verifies the plan and public provenance. It never grants physical
    donor acceptance on the hosted runner; the receiver rehashes those files.
    """
    envelope_path = Path("ci/lean/native-interior-cache-extract-d032.json")
    packed_path = Path("ci/lean/native-interior-cache-extract-d032.control.json.gz")
    source_path = Path("tools/lean/native_interior_cache_extract_d032.py")
    receipt_path = Path("docs/validation/native-interior-charts-d032/cache-transport-receipt-d032.json")
    require(sha(envelope_path) == PREVIOUS_ENVELOPE_SHA and sha(packed_path) == PREVIOUS_PACKED_SHA and
            sha(source_path) == PREVIOUS_EXTRACTOR_SHA and sha(receipt_path) == PREVIOUS_RECEIPT_SHA,
            "First-tranche reviewed control/helper/receipt changed")
    packed = packed_path.read_bytes()
    require(len(packed) == 2351030, "First-tranche compressed control size differs")
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw = stream.read(13823300)
    require(len(raw) == 13823299 and hashlib.sha256(raw).hexdigest() == PREVIOUS_CONTROL_SHA,
            "First-tranche raw control differs")
    previous = json.loads(raw)
    declared = control["previous_tranche"]
    expected = {"run_id": PREVIOUS_RUN, "run_attempt": 1, "head_sha": PREVIOUS_HEAD, "parts": 37,
                "control_sha256": PREVIOUS_CONTROL_SHA, "control_envelope_sha256": PREVIOUS_ENVELOPE_SHA,
                "compressed_control_sha256": PREVIOUS_PACKED_SHA, "extractor_sha256": PREVIOUS_EXTRACTOR_SHA,
                "complete_transport_report_sha256": PREVIOUS_TRANSPORT_SHA,
                "physical_cohort_index_sha256": PREVIOUS_INDEX_SHA, "cohort_modules": 2732,
                "output_companions": 16392}
    require(all(declared.get(key) == value for key, value in expected.items()),
            "First-tranche donor contract differs")
    require(control["primary_modules"] == previous["primary_modules"] and
            len(control["cohort_modules"]) == len(control["project_sources_sha256"]) == 3345 and
            len(set(control["cohort_modules"]) - set(previous["cohort_modules"])) == 613 and
            control["expected_parts"] == 12, "Combined cohort or exact part count differs")
    require(control["configuration_sha256"] == previous["configuration_sha256"] and
            control["provider"] == previous["provider"], "Prior source/provider contract changed")
    original_outputs = set()
    for module, record in previous["cohort_modules"].items():
        require(control["cohort_modules"].get(module) == record and
                control["project_sources_sha256"].get(module) == previous["project_sources_sha256"][module],
                f"Prior cohort source/receipt/tuple contract changed: {module}")
        for suffix, value in record["outputs"].items():
            name = value["member"]
            original_outputs.add(name)
            donor = control["local_donors"].get(name, {})
            expected_path = "/workspace/library-files/jain-d032-local/old-cohort-transfer/namespace/" + module.replace(".", "/") + suffix
            require(donor.get("sha256") == value["sha256"] and donor.get("bytes") == value["bytes"] and
                    donor.get("resolved_path") == expected_path and
                    donor.get("origin") == "authenticated-first-tranche-private-namespace",
                    f"Prior physical donor reference differs: {name}")
    selected_outputs = {name: row for name, row in control["selected_members"].items() if row["role"] == "artifact"}
    require(not set(selected_outputs) & original_outputs and len(selected_outputs) == 2700 and
            sum(row["bytes"] for row in selected_outputs.values()) == 578712990 and
            len(control["local_donors"]) == 17370,
            "Additional transfer repeats prior bulk bytes or changes the reviewed byte budget")
    require(control["local_donor_plan_sha256"] == EXTRA_PLAN_SHA and
            control["extra_tranche"]["source_plan_sha256"] == EXTRA_PLAN_SHA,
            "Additional donor-plan identity differs")
    receipt = json.loads(receipt_path.read_bytes())
    require(receipt["transfer_run"] == PREVIOUS_RUN and receipt["transfer_head"] == PREVIOUS_HEAD and
            receipt["part_count"] == 37 and len(receipt["parts"]) == 37 and
            receipt["selected_members"] == 17355 and receipt["selected_bytes"] == 2289626044 and
            receipt["complete_transport_report_sha256"] == PREVIOUS_TRANSPORT_SHA and
            receipt["physical_cohort_index"]["sha256"] == PREVIOUS_INDEX_SHA,
            "First-tranche complete reception record differs")
    metadata = {"metadata/previous-control-envelope.json": envelope_path.read_bytes(),
                "metadata/previous-control.json.gz": packed,
                "metadata/previous-extractor.py": source_path.read_bytes(),
                "metadata/previous-reception.json": receipt_path.read_bytes()}
    if check_provider:
        run = api(f"repos/{REPOSITORY}/actions/runs/{PREVIOUS_RUN}")
        catalog = api(f"repos/{REPOSITORY}/actions/runs/{PREVIOUS_RUN}/artifacts?per_page=100")
        require(run["id"] == PREVIOUS_RUN and run["head_sha"] == PREVIOUS_HEAD and run["run_attempt"] == 1 and
                run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "success" and
                run["path"] == ".github/workflows/native-interior-cache-extract-d032.yml" and
                run["head_repository"]["full_name"] == REPOSITORY, "First transfer provider run differs")
        artifacts = {row["id"]: row for row in catalog["artifacts"]}
        require(len(artifacts) == len(catalog["artifacts"]) == 37 and
                set(artifacts) == {row["artifact_id"] for row in receipt["parts"]},
                "First transfer provider artifact inventory differs")
        for part in receipt["parts"]:
            row = artifacts[part["artifact_id"]]
            require(row["name"] == f"native-interior-cache-d032-part{part['part']:02d}" and
                    row["digest"] == "sha256:" + part["zip_sha256"] and not row["expired"] and
                    row["workflow_run"]["id"] == PREVIOUS_RUN and row["workflow_run"]["head_sha"] == PREVIOUS_HEAD,
                    "First transfer provider artifact digest/head differs")
        metadata["metadata/previous-provider-run.json"] = encode(run)
        metadata["metadata/previous-provider-artifacts.json"] = encode(catalog)
    return metadata


def validate_inventory(control, inventory, archive_record):
    require(inventory["schema"] == "jain-transferable-project-checkpoint/v1" and
            inventory["repository"] == REPOSITORY and len(inventory["files"]) == 31867 and
            len(inventory["accepted_modules"]) == 3844 and inventory["uncompressed_bytes"] == UNCOMPRESSED_BYTES,
            "Old inventory identity or counts differ")
    marker, export = inventory["producer_marker"], inventory["export"]
    require(marker["schema"] == "ordinary-injectivity-exact-source-cache/v1" and
            marker["source_commit"] == PROOF_SOURCE and marker["compiler_sha256"] == COMPILER and
            str(marker["run_id"]) == str(RUN) and str(marker["run_attempt"]) == "1" and
            str(export["run_id"]) == str(RUN) and str(export["run_attempt"]) == "1" and
            export["head_sha"] == PRODUCER_HEAD and export["workflow_commit"] == PRODUCER_WORKFLOW and
            export["workflow_sha"] == PRODUCER_WORKFLOW, "Old proof/export provenance differs")
    require(archive_record["schema"] == "jain-project-checkpoint-archive/v1" and
            archive_record["archive_bytes"] == TAR_BYTES and archive_record["archive_sha256"] == TAR_SHA and
            archive_record["inventory_sha256"] == INVENTORY_SHA and archive_record["modules"] == 3844 and
            archive_record["files"] == 31867 and archive_record["uncompressed_bytes"] == UNCOMPRESSED_BYTES and
            archive_record["producer_marker"] == marker, "Old archive envelope differs")
    for name, expected in inventory["files"].items():
        require(canonical(name) and isinstance(expected["bytes"], int) and expected["bytes"] >= 0 and
                SHA.fullmatch(expected["sha256"]) is not None, f"Unsafe inventory member: {name}")
    for name, selected in control["selected_members"].items():
        require(name in inventory["files"] and
                {key: selected[key] for key in ("bytes", "sha256")} == inventory["files"][name],
                f"Selected bytes not bound by old inventory: {name}")
    all_outputs = {}
    for module, record in control["cohort_modules"].items():
        require(module in inventory["accepted_modules"], f"Cohort module missing from old inventory: {module}")
        accepted = inventory["accepted_modules"][module]
        require(record["receipt_member"] == accepted["receipt"] and
                object_sha(accepted["source_and_imports"]) == record["original_inputs_sha256"],
                f"Original input inventory differs: {module}")
        require(set(record["outputs"]) == set(SUFFIXES), f"Incomplete old output tuple: {module}")
        for suffix, output in record["outputs"].items():
            require(output["member"] == LIB_MEMBER + module.replace(".", "/") + suffix and
                    inventory["files"].get(output["member"]) ==
                    {key: output[key] for key in ("bytes", "sha256")}, f"Old output identity differs: {module}")
            all_outputs[output["member"]] = {key: output[key] for key in ("bytes", "sha256")}
        for member in [record["receipt_member"], record["log_member"], *record["history_members"]]:
            require(member in control["selected_members"], f"Cohort provenance omitted from transfer: {member}")
    selected_outputs = {name for name, value in control["selected_members"].items() if value["role"] == "artifact"}
    donors = control["local_donors"]
    require(not (selected_outputs & set(donors)) and selected_outputs | set(donors) == set(all_outputs),
            "Transferred and retained companions do not partition the complete old cohort")
    for name, donor in donors.items():
        require({key: donor[key] for key in ("bytes", "sha256")} == all_outputs[name],
                f"Retained donor plan differs from old output tuple: {name}")


def allocate_parts(control, metadata):
    """Keep metadata in part01 and module groups together in later parts."""
    metadata_bytes = sum(len(raw) for raw in metadata.values())
    require(metadata_bytes <= MAX_PART_BYTES - PART_RESERVE, "Provenance exceeds metadata part budget")
    assignments, sizes, modules = {}, {1: metadata_bytes, 2: 0}, {1: [], 2: []}
    part = 2
    for module in control["module_order"]:
        record = control["cohort_modules"][module]
        names = [record["receipt_member"], record["log_member"], *record["history_members"]]
        names.extend(output["member"] for output in record["outputs"].values()
                     if output["member"] in control["selected_members"])
        names = [name for name in dict.fromkeys(names) if name not in assignments]
        amount = sum(control["selected_members"][name]["bytes"] for name in names)
        require(amount <= MAX_PART_BYTES - PART_RESERVE, f"One module exceeds part bound: {module}")
        if sizes[part] + amount > MAX_PART_BYTES - PART_RESERVE:
            part += 1
            sizes[part], modules[part] = 0, []
        require(part <= MAX_PARTS, "Minimal transfer exceeds the authorized bounded part count")
        for name in names:
            assignments[name] = part
        sizes[part] += amount
        modules[part].append(module)
    for name in sorted(set(control["selected_members"]) - set(assignments)):
        require(control["selected_members"][name]["role"] == "producer-marker",
                f"Unassigned non-marker selection: {name}")
        amount = control["selected_members"][name]["bytes"]
        require(sizes[1] + amount <= MAX_PART_BYTES - PART_RESERVE, "Metadata marker exceeds bound")
        assignments[name], sizes[1] = 1, sizes[1] + amount
    return assignments, sizes, modules


def extract_stream(stream, destination, inventory, control, assignments):
    seen, extracted, total, inventory_seen = set(), set(), 0, False
    selected = control["selected_members"]
    with tarfile.open(fileobj=stream, mode="r|gz") as archive:
        for member in archive:
            name = member.name
            require(canonical(name) and member.isfile(), f"Unsafe old tar member: {name}")
            if name == "inventory.json":
                require(not inventory_seen and seen == set(inventory["files"]) and
                        member.size == INVENTORY_BYTES, "Unexpected final inventory member")
                with archive.extractfile(member) as reader:
                    require(hashlib.file_digest(reader, "sha256").hexdigest() == INVENTORY_SHA,
                            "Appended inventory checksum differs")
                inventory_seen = True
                continue
            require(not inventory_seen and name not in seen and name in inventory["files"],
                    f"Duplicate, unlisted, or out-of-order tar member: {name}")
            require(member.size == inventory["files"][name]["bytes"], f"Original tar size differs: {name}")
            seen.add(name)
            total += member.size
            require(total <= UNCOMPRESSED_BYTES, "Uncompressed archive exceeds pinned size")
            if name not in selected:
                continue
            target = destination / f"part{assignments[name]:02d}" / "members" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            hasher, count = hashlib.sha256(), 0
            with archive.extractfile(member) as reader, target.open("xb") as output:
                while block := reader.read(1024 * 1024):
                    output.write(block)
                    hasher.update(block)
                    count += len(block)
            require(count == selected[name]["bytes"] and hasher.hexdigest() == selected[name]["sha256"],
                    f"Transferred member checksum differs: {name}")
            extracted.add(name)
    require(inventory_seen and seen == set(inventory["files"]) and total == UNCOMPRESSED_BYTES and
            extracted == set(selected), "Incomplete authenticated selected transfer")


def original_project_artifact(path, logical_base):
    prefix = logical_base + "/" + LIB_MEMBER
    if not path.startswith(prefix):
        return None
    relative = path[len(prefix):]
    for suffix in sorted(SUFFIXES, key=len, reverse=True):
        if relative.endswith(suffix):
            return relative[:-len(suffix)].replace("/", "."), suffix
    raise ValueError(f"Unexpected imported project artifact: {path}")


def validate_receipts(destination, inventory, control, assignments):
    cohort, checked = control["cohort_modules"], {}
    logical_base = inventory["logical_base"]
    def transferred(name):
        return destination / f"part{assignments[name]:02d}" / "members" / name
    for module, entry in cohort.items():
        receipt = json.loads(transferred(entry["receipt_member"]).read_text())
        inputs = receipt["source_and_imports_before"]
        require(receipt["module"] == module and receipt["exit_code"] == 0 and receipt["stable"] is True and
                receipt["all_six_artifacts"] is True and inputs == receipt["source_and_imports_after"] and
                inputs == inventory["accepted_modules"][module]["source_and_imports"] and
                receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER,
                f"Historical compiler receipt differs: {module}")
        expected_outputs = {logical_base + "/" + value["member"]: value["sha256"]
                            for value in entry["outputs"].values()}
        require(receipt["artifacts"] == expected_outputs, f"Historical output tuple differs: {module}")
        require(sha(transferred(entry["log_member"])) == receipt["log_sha256"],
                f"Historical compiler log differs: {module}")
        own_source = logical_base + "/unit-vector-flows-lean/" + module.replace(".", "/") + ".lean"
        require(inputs.get(own_source) == control["project_sources_sha256"][module],
                f"Historical/current own source differs: {module}")
        dependencies = {}
        for original, expected in inputs.items():
            parsed = original_project_artifact(original, logical_base)
            if parsed:
                dependency, suffix = parsed
                require(dependency in cohort and cohort[dependency]["outputs"][suffix]["sha256"] == expected,
                        f"Incompatible historical project import: {module}: {original}")
                dependencies.setdefault(dependency, set()).add(suffix)
            elif original.startswith(logical_base + "/unit-vector-flows-lean/JainFirst/") and original.endswith(".lean"):
                dependency = original.split("/unit-vector-flows-lean/", 1)[1][:-5].replace("/", ".")
                require(control["project_sources_sha256"].get(dependency) == expected,
                        f"Historical/current project dependency source differs: {module}: {dependency}")
        require(all(parts == set(SUFFIXES) for parts in dependencies.values()),
                f"Incomplete six-companion project import snapshot: {module}")
        histories = receipt.get("memoryRetry", {}).get("history", {})
        if "memoryRetry" in receipt:
            require(set(histories) == {"receipt", "log"}, f"Incomplete recorded retry history: {module}")
        actual_history = set()
        for history in histories.values():
            original = history["path"]
            require(original.startswith(logical_base + "/build/receipts/history/"),
                    f"Unsafe recorded retry history: {module}")
            name = original[len(logical_base) + 1:]
            require(name in entry["history_members"] and sha(transferred(name)) == history["sha256"],
                    f"Historical retry record differs: {module}")
            actual_history.add(name)
        require(actual_history == set(entry["history_members"]), f"Unexpected retry-history selection: {module}")
        checked[module] = {"receipt_sha256": sha(transferred(entry["receipt_member"])),
                           "original_inputs_sha256": object_sha(inputs),
                           "project_import_modules": sorted(dependencies),
                           "source_sha256": control["project_sources_sha256"][module],
                           "compiler_sha256": COMPILER,
                           "status": "historical-receipt-and-cohort-tuples-verified"}
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", type=Path, default=Path("ci/lean/native-interior-cache-extra-d032.json"))
    args = parser.parse_args()
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong hosted repository")
    control, raw_control, raw_envelope, packed_control = load_control(args.control)
    previous_metadata = previous_tranche_metadata(control)
    run = api(f"repos/{REPOSITORY}/actions/runs/{RUN}")
    provider = api(f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}")
    require(run["id"] == RUN and run["head_sha"] == PRODUCER_HEAD and run["run_attempt"] == 1 and
            run["event"] == "pull_request" and run["status"] == "completed" and run["conclusion"] == "success" and
            run["path"] == ".github/workflows/ordinary-injectivity-validation.yml" and
            run["head_repository"]["full_name"] == REPOSITORY, "Unexpected original producer run")
    require(provider["id"] == ARTIFACT and not provider["expired"] and provider["size_in_bytes"] == ZIP_BYTES and
            provider["name"] == "ordinary-injectivity-project-checkpoint-47831765399-1" and
            provider["digest"] == "sha256:" + ZIP_SHA and provider["workflow_run"]["id"] == RUN and
            provider["workflow_run"]["head_sha"] == PRODUCER_HEAD, "Unexpected original checkpoint artifact")
    work = Path(os.environ["RUNNER_TEMP"]) / "native-interior-d032-extra-cache-transfer"
    work.mkdir(parents=True, exist_ok=False)
    require(shutil.disk_usage(work).free >= ZIP_BYTES +
            sum(entry["bytes"] for entry in control["selected_members"].values()) + 1024**3,
            "Insufficient disposable runner disk")
    zip_path = work / "original-checkpoint.zip"
    with zip_path.open("xb") as output:
        subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip"],
                       stdout=output, check=True, timeout=900)
    require(zip_path.stat().st_size == ZIP_BYTES and sha(zip_path) == ZIP_SHA, "Original ZIP bytes differ")
    destination = Path("native-interior-cache-extra-d032")
    require(not destination.exists(), "Refusing an existing transfer destination")
    with zipfile.ZipFile(zip_path) as archive:
        infos = archive.infolist()
        require(len(infos) == 3 and {item.filename for item in infos} ==
                {"archive.json", "inventory.json", "project-checkpoint.tar.gz"}, "Unexpected old ZIP members")
        for info in infos:
            require(canonical(info.filename) and not info.is_dir() and
                    not stat.S_ISLNK(info.external_attr >> 16), "Unsafe old ZIP member")
        require(archive.getinfo("inventory.json").file_size == INVENTORY_BYTES and
                archive.getinfo("archive.json").file_size < 4096 and
                archive.getinfo("project-checkpoint.tar.gz").file_size == TAR_BYTES, "Old ZIP member size differs")
        raw_inventory, raw_archive = archive.read("inventory.json"), archive.read("archive.json")
        require(hashlib.sha256(raw_inventory).hexdigest() == INVENTORY_SHA and
                hashlib.sha256(raw_archive).hexdigest() == ARCHIVE_JSON_SHA, "Old metadata checksum differs")
        inventory, archive_record = json.loads(raw_inventory), json.loads(raw_archive)
        validate_inventory(control, inventory, archive_record)
        with archive.open("project-checkpoint.tar.gz") as reader:
            require(hashlib.file_digest(reader, "sha256").hexdigest() == TAR_SHA, "Old tar archive checksum differs")
        metadata = {"metadata/inventory.json": raw_inventory, "metadata/archive.json": raw_archive,
                    "metadata/provider.json": encode(provider), "metadata/provider-run.json": encode(run),
                    "metadata/control.json": raw_control, "metadata/control-envelope.json": raw_envelope,
                    "metadata/control.json.gz": packed_control, "metadata/extractor.py": Path(__file__).read_bytes()}
        metadata.update(previous_metadata)
        assignments, sizes, part_modules = allocate_parts(control, metadata)
        require(max(sizes) == control["expected_parts"], "Actual transfer partition differs from reviewed plan")
        destination.mkdir()
        for name, raw in metadata.items():
            write_new(destination / "part01" / name, raw)
        with archive.open("project-checkpoint.tar.gz") as reader:
            extract_stream(reader, destination, inventory, control, assignments)
    receipt_checks = validate_receipts(destination, inventory, control, assignments)
    validate_sources(control)
    common = {"schema": "native-interior-d032-cache-transfer-part/v1",
              "acceptance": "dependency-candidate-transport-only", "action": ACTION,
              "producer_run": RUN, "producer_artifact": ARTIFACT, "producer_head": PRODUCER_HEAD,
              "proof_source": PROOF_SOURCE, "original_zip_sha256": ZIP_SHA,
              "original_tar_sha256": TAR_SHA, "original_inventory_sha256": INVENTORY_SHA,
              "control_sha256": hashlib.sha256(raw_control).hexdigest(),
              "control_envelope_sha256": hashlib.sha256(raw_envelope).hexdigest(),
              "compressed_control_sha256": hashlib.sha256(packed_control).hexdigest(),
              "extractor_sha256": sha(__file__), "max_part_bytes": MAX_PART_BYTES,
              "tranche": "additional-compiled-companions", "previous_tranche": control["previous_tranche"],
              "extra_tranche": control["extra_tranche"],
              "transfer_run": {key: os.environ.get(key) for key in
                               ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA")},
              "checkout_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
              "remaining_requirement": "Consumer must authenticate every retained local donor and all external/builtin imported bytes, preserve the complete current source closure, and freshly compile action roots/audits. No proof acceptance is granted."}
    total_parts = max(sizes)
    summaries = []
    for number in range(1, total_parts + 1):
        part = destination / f"part{number:02d}"
        members = {name: control["selected_members"][name] for name, n in assignments.items() if n == number}
        receipt_subset = {m: receipt_checks[m] for m in part_modules[number]}
        manifest = {**common, "part": number, "total_parts": total_parts,
                    "modules": part_modules[number], "members": members,
                    "receipt_checks": receipt_subset, "payload_bytes": sizes[number],
                    "metadata_files": {name: {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
                                       for name, raw in metadata.items()} if number == 1 else {}}
        raw = encode(manifest)
        require(sizes[number] + len(raw) <= MAX_PART_BYTES, f"Part manifest exceeds bounded size: {number}")
        write_new(part / "part.json", raw)
        actual_size = sum(path.stat().st_size for path in part.rglob("*") if path.is_file())
        require(actual_size == sizes[number] + len(raw) and actual_size <= MAX_PART_BYTES,
                f"Unexpected part payload inventory/size: {number}")
        summaries.append({"part": number, "files": len(members), "bytes": actual_size,
                          "manifest_sha256": hashlib.sha256(raw).hexdigest()})
    print(json.dumps({"acceptance": common["acceptance"], "primary_modules": len(control["primary_modules"]),
                      "cohort_modules": len(control["cohort_modules"]), "parts": summaries,
                      "selected_members": len(assignments),
                      "selected_bytes": sum(entry["bytes"] for entry in control["selected_members"].values())}, indent=2))


if __name__ == "__main__":
    main()
