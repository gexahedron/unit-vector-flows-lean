#!/usr/bin/env python3
"""Extract exact evidence from one pinned standard Lean CI checkpoint.

Derived from native_interior_cache_inspect_d032.py. This program only reads
GitHub artifacts and writes a bounded evidence packet. It never restores a
cache, executes Lean, changes sources, or grants mathematical acceptance.
"""

import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-phase-normalization-20261210-5e363"
PIN = Path("docs/validation/continuation-phase-normalization-5e363/extraction-pin.json")
DESTINATION = Path("continuation-phase-evidence-5e363")
SCHEMA = "jain-lean-checkpoint-v1"
PRODUCER_WORKFLOWS = frozenset({".github/workflows/lean-ci.yml",
    ".github/workflows/continuation-phase-validate-5e363.yml"})
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PREFIX = "JainFirst.Unconditional.ContinuationPhaseNormalization."
IMPLEMENTATION = ("Core", "SequenceRoots", "PhaseReturn", "Domain",
                  "ReferenceDerivative", "ReferenceIntegral", "Native")
AUDITS = ("Audit", "AuditScan")
MODULES = {PREFIX + name for name in IMPLEMENTATION + AUDITS}
CONTRIBUTION = "ci/lean/contributions/continuation-phase-normalization-20261210-5e363.json"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MAX_MEMBER = 64 * 1024**2
MAX_EXPORT = 256 * 1024**2
MAX_UNPACKED = 64 * 1024**3
HEX64 = re.compile(r"[0-9a-f]{64}")
HEX40 = re.compile(r"[0-9a-f]{40}")


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def get_json(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def digest(stream):
    return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical_name(name):
    path = PurePosixPath(name)
    return (isinstance(name, str) and name and not path.is_absolute()
            and ".." not in path.parts and path.as_posix() == name
            and "\\" not in name)


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Export:
    def __init__(self):
        DESTINATION.mkdir(exist_ok=False)
        self.files = {}
        self.total = 0

    def save(self, name, data):
        require(canonical_name(name) and name not in self.files, "Invalid export path")
        self.total += len(data)
        require(len(data) <= MAX_MEMBER and self.total <= MAX_EXPORT,
                "Evidence packet exceeds bounded export budget")
        path = DESTINATION / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as output:
            output.write(data)
        self.files[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def source_bytes(commit, path):
    require(canonical_name(path), "Invalid source path")
    entry = get_json(f"repos/{REPO}/contents/{path}?ref={commit}")
    require(entry["type"] == "file" and entry["path"] == path
            and entry["encoding"] == "base64" and entry["size"] <= MAX_MEMBER,
            "Unexpected source API record")
    data = base64.b64decode(entry["content"])
    require(len(data) == entry["size"], "Source API size mismatch")
    return data


def inspect_tar(stream, pin, packet):
    with tarfile.open(fileobj=stream, mode="r|gz") as tar:
        first = tar.next()
        require(first is not None and first.name == "checkpoint.json"
                and first.isfile() and 0 <= first.size <= MAX_MEMBER,
                "Unexpected checkpoint manifest")
        raw = tar.extractfile(first).read()
        require(len(raw) == first.size, "Truncated checkpoint manifest")
        marker = json.loads(raw)
        identity = marker["identity"]
        producer = marker["producer"]
        require(marker["schema"] == SCHEMA and identity["schema"] == SCHEMA
                and marker["source_commit"] == pin["executed_sha"]
                and identity["compiler_sha256"] == COMPILER
                and identity["platform"] == "Linux"
                and identity["architecture"] == "x86_64"
                and producer == {
                    "GITHUB_REPOSITORY": REPO,
                    "GITHUB_RUN_ID": str(pin["run_id"]),
                    "GITHUB_RUN_ATTEMPT": str(pin["run_attempt"]),
                    "GITHUB_WORKFLOW_SHA": pin["executed_sha"],
                    "GITHUB_EVENT_NAME": "pull_request",
                    "GITHUB_SHA": pin["executed_sha"],
                }, "Checkpoint compiler/source/producer mismatch")
        abi = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32]
        expected = marker["files_sha256"]
        require(isinstance(expected, dict) and "checkpoint.json" not in expected,
                "Invalid checkpoint inventory")
        for name, checksum in expected.items():
            require(canonical_name(name)
                    and (name.startswith(f"cache/{abi}/") or name.startswith("runs/"))
                    and isinstance(checksum, str) and HEX64.fullmatch(checksum),
                    f"Invalid checkpoint inventory entry: {name}")
        run_dirs = {PurePosixPath(name).parts[1] for name in expected if name.startswith("runs/")}
        require(len(run_dirs) == 1, "Expected exactly one compiler run directory")
        run_prefix = "runs/" + next(iter(run_dirs)) + "/"
        packet.save("checkpoint.json", raw)
        seen, selected, total = set(), {}, len(raw)
        while True:
            member = tar.next()
            if member is None:
                break
            name = member.name
            require(member.isfile() and name in expected and name not in seen
                    and canonical_name(name) and member.size >= 0,
                    f"Unexpected checkpoint member: {name}")
            seen.add(name)
            total += member.size
            require(total <= MAX_UNPACKED, "Checkpoint exceeds stream size bound")
            keep = name.startswith(run_prefix)
            require(not keep or member.size <= MAX_MEMBER, "Oversized compiler-run member")
            hasher, chunks, count = hashlib.sha256(), [], 0
            body = tar.extractfile(member)
            while chunk := body.read(1024**2):
                hasher.update(chunk)
                count += len(chunk)
                if keep:
                    chunks.append(chunk)
            checksum = hasher.hexdigest()
            require(count == member.size and checksum == expected[name],
                    f"Checkpoint member checksum mismatch: {name}")
            if keep:
                packet.save("selected/" + name, b"".join(chunks))
                selected[name] = checksum
        require(seen == set(expected), "Checkpoint member inventory mismatch")
    return marker, run_prefix, selected, {"checked_member_count": len(seen),
                                        "uncompressed_bytes": total, "abi_key": abi}


def validate_run(marker, run_prefix, selected, pin, packet):
    require(pin["producer_workflow"] in PRODUCER_WORKFLOWS, "Unreviewed producer workflow")
    directory = DESTINATION / "selected" / run_prefix
    plan = json.loads((directory / "plan.json").read_bytes())
    summary = json.loads((directory / "summary.json").read_bytes())
    strict = json.loads((directory / "strict-results.json").read_bytes())
    inherited = json.loads((directory / "strict-inherited.json").read_bytes())
    require(plan["schema"] == SCHEMA
            and plan["action"] == "continuation-maps--breaking-phase-normalization"
            and plan["source_commit"] == pin["executed_sha"]
            and set(plan["roots"]) == MODULES and len(plan["roots"]) == len(MODULES)
            and set(plan["audits"]) == {PREFIX + name for name in AUDITS}
            and plan["source_sha256"] == pin["source_sha256"], "Compiler plan mismatch")
    require(summary["schema"] == SCHEMA
            and summary["status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0 and summary["plan"] == plan
            and summary["identity"] == marker["identity"], "Unsuccessful or mismatched summary")
    require(inherited["inputs_stable"] is True
            and set(inherited["owned_roots"]) == MODULES,
            "Inherited dependency stability/ownership mismatch")
    records = strict["records"]
    require(len(records) == len(MODULES)
            and {record["module"] for record in records} == MODULES
            and set(strict["audits"]) == {PREFIX + name for name in AUDITS},
            "Strict receipt inventory mismatch")
    outputs = {}
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True
                and record["source_sha256"] == plan["source_sha256"][module]
                and record["compiler_sha256"] == COMPILER
                and "-DwarningAsError=true" in record["compiler_command"]
                and "-j1" in record["compiler_command"], f"Invalid strict receipt: {module}")
        log_name = run_prefix + "logs/" + module + ".log"
        require(selected[log_name] == record["log_sha256"], "Strict log checksum mismatch")
        require(record["outputs_sha256"], "Missing strict owned outputs")
        stem = "strict/" + module.replace(".", "/")
        for name, checksum in record["outputs_sha256"].items():
            require(name.startswith(stem + ".") and "/" not in name[len(stem) + 1:]
                    and name not in outputs and selected[run_prefix + name] == checksum,
                    "Strict owned output checksum/path mismatch")
            outputs[name] = checksum
    require({name for name in selected if name.startswith(run_prefix + "strict/")}
            == {run_prefix + name for name in outputs}, "Unreceipted strict owned output")
    source_paths = CONFIGS + (CONTRIBUTION, "tools/lean/ci.py", "tools/lean/lean_gate.py",
                              pin["producer_workflow"])
    if pin["producer_workflow"] == ".github/workflows/continuation-phase-validate-5e363.yml":
        source_paths += ("tools/lean/continuation_phase_bootstrap_5e363.py",
                         "tools/lean/continuation_phase_extract_5e363.py")
    for module in sorted(MODULES):
        path = module.replace(".", "/") + ".lean"
        data = source_bytes(pin["executed_sha"], path)
        require(hashlib.sha256(data).hexdigest() == plan["source_sha256"][module],
                f"Executed source checksum mismatch: {module}")
        packet.save("sources/" + path, data)
    for path in source_paths:
        data = source_bytes(pin["executed_sha"], path)
        if path in CONFIGS:
            require(hashlib.sha256(data).hexdigest() == marker["identity"]["configuration"][path],
                    "Executed configuration checksum mismatch")
        if path == CONTRIBUTION:
            contribution = json.loads(data)
            require(contribution["action"] == "continuation-maps--breaking-phase-normalization"
                    and set(contribution["roots"]) == {PREFIX + name for name in IMPLEMENTATION}
                    and set(contribution["audits"]) == {PREFIX + name for name in AUDITS},
                    "Executed contribution manifest mismatch")
        packet.save("sources/" + path, data)
    return {"owned_roots": sorted(MODULES), "all_strict_records_passed": True,
            "strict_owned_output_count": len(outputs), "source_hashes": plan["source_sha256"]}


def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong extraction branch")
    raw_pin = PIN.read_bytes()
    pin = json.loads(raw_pin)
    require(HEX40.fullmatch(pin["head_sha"]) and HEX40.fullmatch(pin["executed_sha"])
            and HEX64.fullmatch(pin["artifact_zip_sha256"])
            and set(pin["source_sha256"]) == MODULES
            and pin["producer_workflow"] in PRODUCER_WORKFLOWS, "Invalid extraction pins")
    run = get_json(f"repos/{REPO}/actions/runs/{pin['run_id']}")
    require(run["head_sha"] == pin["head_sha"] and run["event"] == "pull_request"
            and run["head_branch"] == BRANCH and run["status"] == "completed"
            and run["conclusion"] == "success" and run["run_attempt"] == pin["run_attempt"]
            and run["path"] == pin["producer_workflow"]
            and run["head_repository"]["full_name"] == REPO, "Unexpected checkpoint producer")
    artifact = get_json(f"repos/{REPO}/actions/artifacts/{pin['artifact_id']}")
    require(not artifact["expired"]
            and artifact["name"] == f"lean-checkpoint-{pin['run_attempt']}"
            and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == pin["head_sha"]
            and artifact["size_in_bytes"] == pin["artifact_zip_bytes"]
            and artifact["digest"] == "sha256:" + pin["artifact_zip_sha256"],
            "Unexpected artifact identity")
    work = Path(os.environ["RUNNER_TEMP"]) / "continuation-phase-extraction-5e363"
    work.mkdir(parents=True, exist_ok=False)
    archive_path = work / "checkpoint.zip"
    with archive_path.open("xb") as output:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{pin['artifact_id']}/zip"],
                       stdout=output, check=True, timeout=600)
    with archive_path.open("rb") as stream:
        zip_hash = digest(stream)
    require(archive_path.stat().st_size == pin["artifact_zip_bytes"]
            and zip_hash == pin["artifact_zip_sha256"], "Artifact ZIP checksum/size mismatch")
    packet = Export()
    packet.save("extraction-pin.json", raw_pin)
    packet.save("producer-run.json", encoded(run))
    packet.save("artifact.json", encoded(artifact))
    with zipfile.ZipFile(archive_path) as archive:
        require(sorted(archive.namelist()) == ["checkpoint.sha256", "checkpoint.tar.gz"],
                "Unexpected ZIP inventory")
        require(archive.getinfo("checkpoint.sha256").file_size <= 1024,
                "Oversized checkpoint checksum")
        checksum = archive.read("checkpoint.sha256")
        fields = checksum.decode().split()
        require(len(fields) == 2 and HEX64.fullmatch(fields[0])
                and fields[1] in ("checkpoint.tar.gz", "*checkpoint.tar.gz"),
                "Malformed checkpoint checksum")
        with archive.open("checkpoint.tar.gz") as stream:
            tar_hash = digest(stream)
        require(tar_hash == fields[0], "Checkpoint TAR checksum mismatch")
        packet.save("checkpoint.sha256", checksum)
        with archive.open("checkpoint.tar.gz") as stream:
            marker, run_prefix, selected, report = inspect_tar(stream, pin, packet)
    report.update(validate_run(marker, run_prefix, selected, pin, packet))
    report.update(schema="continuation-phase-checkpoint-extraction-v1",
                  producer_run=pin["run_id"], producer_attempt=pin["run_attempt"],
                  executed_source_commit=pin["executed_sha"], artifact_id=pin["artifact_id"],
                  producer_workflow=pin["producer_workflow"],
                  artifact_zip_sha256=zip_hash, checkpoint_tar_sha256=tar_hash,
                  inspector_checkout=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  acceptance="exact-compiler-evidence-only-independent-review-required",
                  limitation="No Lean execution or cache restoration; no mathematical acceptance.",
                  exported_files=dict(packet.files), export_bytes_before_report=packet.total)
    packet.save("extraction.json", encoded(report))
    print(json.dumps({"producer_run": pin["run_id"], "source": pin["executed_sha"],
                      "exported_files": len(packet.files), "exported_bytes": packet.total,
                      "acceptance": report["acceptance"]}, indent=2))


if __name__ == "__main__":
    main()
