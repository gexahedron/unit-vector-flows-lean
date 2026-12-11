#!/usr/bin/env python3
"""Read the authenticated manifest of a large existing main-branch checkpoint.

Run on GitHub Actions so the original archive need not be materialized on the
space-constrained local executor. Only bounded metadata is exported. This is
cache discovery, not proof acceptance and not permission to trust new sources.
"""

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import subprocess
import tarfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
RUN = 48301018681
ARTIFACT = 16283546905
SOURCE = "3ae9a153e7916263794355a749c7c9dd4882bdee"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SCHEMA = "jain-lean-checkpoint-v1"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MAX_MANIFEST = 64 * 1024**2
MAX_MEMBER = 8 * 1024**2
MAX_EXPORT = 128 * 1024**2
MAX_UNPACKED = 64 * 1024**3
REPORT_RESERVE = 4 * 1024**2
RUN_RECORDS = {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json"}


def get_json(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def digest(stream):
    return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def canonical_name(name):
    path = PurePosixPath(name)
    return (not path.is_absolute() and ".." not in path.parts and
            path.as_posix() == name and "\\" not in name)


def metadata_member(name, cache_prefix):
    """Select only Lake mappings and original compiler-run diagnostics."""
    if name.startswith(cache_prefix + "outputs/"):
        return name.endswith(".json")
    if name.startswith(cache_prefix + "revisions/"):
        return name.endswith(".jsonl")
    parts = PurePosixPath(name).parts
    if len(parts) == 3 and parts[0] == "runs" and parts[2] in RUN_RECORDS:
        return True
    return (len(parts) >= 4 and parts[0] == "runs" and parts[2] == "logs" and
            name.endswith(".log"))


def inspect_tar(stream, destination, initial_files):
    """Stream bounded metadata; never restore or execute cache contents."""
    with tarfile.open(fileobj=stream, mode="r|gz") as tar:
        first = tar.next()
        if (first is None or first.name != "checkpoint.json" or
                not first.isfile() or not 0 <= first.size <= MAX_MANIFEST):
            raise ValueError("Unexpected checkpoint manifest")
        raw_manifest = tar.extractfile(first).read()
        if len(raw_manifest) != first.size:
            raise ValueError("Truncated checkpoint manifest")
        manifest = json.loads(raw_manifest)
        identity = manifest["identity"]
        producer = manifest["producer"]
        configurations = {}
        for name in CONFIGS:
            with Path(name).open("rb") as config:
                configurations[name] = digest(config)
        if (manifest["source_commit"] != SOURCE or
                manifest["schema"] != SCHEMA or identity["schema"] != SCHEMA or
                identity["compiler_sha256"] != COMPILER or
                identity["platform"] != platform.system() or
                identity["architecture"] != platform.machine() or
                identity["configuration"] != configurations or
                producer["GITHUB_REPOSITORY"] != REPO or
                producer["GITHUB_SHA"] != SOURCE or
                producer["GITHUB_WORKFLOW_SHA"] != SOURCE or
                producer["GITHUB_EVENT_NAME"] != "push" or
                str(producer["GITHUB_RUN_ID"]) != str(RUN) or
                str(producer["GITHUB_RUN_ATTEMPT"]) != "1"):
            raise ValueError("Checkpoint manifest provenance/configuration mismatch")
        abi = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32]
        cache_prefix = f"cache/{abi}/"
        expected = manifest["files_sha256"]
        if not isinstance(expected, dict) or "checkpoint.json" in expected:
            raise ValueError("Invalid checkpoint file inventory")
        for name, sha256 in expected.items():
            if (not canonical_name(name) or
                    not (name.startswith(cache_prefix) or name.startswith("runs/")) or
                    not isinstance(sha256, str) or re.fullmatch(r"[0-9a-f]{64}", sha256) is None):
                raise ValueError(f"Invalid checkpoint inventory entry: {name}")
        destination.mkdir(exist_ok=False)
        initial_files = {**initial_files, "checkpoint.json": raw_manifest}
        exported_bytes = sum(len(data) for data in initial_files.values())
        if exported_bytes > MAX_EXPORT - REPORT_RESERVE:
            raise ValueError("Initial metadata exceeds bounded export budget")
        for name, data in initial_files.items():
            with (destination / name).open("xb") as output:
                output.write(data)
        seen, exported, omitted = set(), {}, {}
        uncompressed_bytes = first.size
        while True:
            member = tar.next()
            if member is None:
                break
            name = member.name
            if (not member.isfile() or name not in expected or name in seen or
                    not canonical_name(name) or member.size < 0):
                raise ValueError(f"Unexpected checkpoint member: {name}")
            seen.add(name)
            uncompressed_bytes += member.size
            if uncompressed_bytes > MAX_UNPACKED:
                raise ValueError("Checkpoint exceeds uncompressed size bound")
            if not metadata_member(name, cache_prefix):
                continue
            reason = None
            if member.size > MAX_MEMBER:
                reason = "member-exceeds-8-MiB-metadata-limit"
            elif exported_bytes + member.size > MAX_EXPORT - REPORT_RESERVE:
                reason = "bounded-export-budget-exhausted"
            if reason:
                omitted[name] = {"bytes": member.size, "sha256": expected[name],
                                 "reason": reason, "individual_member_hash_checked": False}
                continue
            data = tar.extractfile(member).read()
            actual_hash = hashlib.sha256(data).hexdigest()
            if len(data) != member.size or actual_hash != expected[name]:
                raise ValueError(f"Selected checkpoint member checksum mismatch: {name}")
            path = destination / "selected" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(data)
            exported_bytes += len(data)
            exported[name] = {"bytes": len(data), "sha256": actual_hash}
        if seen != set(expected):
            raise ValueError("Streamed checkpoint member inventory mismatch")
    return {
        "acceptance": "cache-discovery-only",
        "limitation": "No compiled artifacts exported or restored; metadata is not mathematical acceptance or permission to reuse artifacts without source/import/output qualification.",
        "manifest_sha256": hashlib.sha256(raw_manifest).hexdigest(),
        "listed_files": len(expected), "streamed_members": len(seen),
        "uncompressed_bytes": uncompressed_bytes,
        "checkout_configuration_sha256": configurations,
        "checkpoint_identity": identity, "abi_key": abi,
        "limits_bytes": {"manifest": MAX_MANIFEST, "selected_member": MAX_MEMBER,
                         "total_export": MAX_EXPORT, "uncompressed_stream": MAX_UNPACKED},
        "exported_metadata": exported, "omitted_metadata": omitted,
        "exported_bytes_before_report": exported_bytes,
    }


def main():
    if os.environ.get("GITHUB_REPOSITORY") != REPO:
        raise ValueError("Wrong repository")
    run = get_json(f"repos/{REPO}/actions/runs/{RUN}")
    if (run["head_sha"] != SOURCE or run["event"] != "push" or
            run["head_branch"] != "main" or run["conclusion"] != "success" or
            run["path"] != ".github/workflows/lean-ci.yml" or run["run_attempt"] != 1 or
            run["head_repository"]["full_name"] != REPO):
        raise ValueError("Unexpected checkpoint producer")
    artifact = get_json(f"repos/{REPO}/actions/artifacts/{ARTIFACT}")
    if (artifact["expired"] or artifact["name"] != "lean-checkpoint-1" or
            artifact["workflow_run"]["id"] != RUN or
            artifact["workflow_run"]["head_sha"] != SOURCE):
        raise ValueError("Unexpected artifact identity")
    work = Path(os.environ["RUNNER_TEMP"]) / "native-interior-d032-cache-inspection"
    work.mkdir(parents=True, exist_ok=False)
    archive_path = work / "checkpoint.zip"
    with archive_path.open("xb") as output:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"],
                       stdout=output, check=True, timeout=600)
    with archive_path.open("rb") as stream:
        zip_hash = digest(stream)
    if artifact.get("digest") and artifact["digest"] != "sha256:" + zip_hash:
        raise ValueError("Original artifact digest mismatch")
    with zipfile.ZipFile(archive_path) as archive:
        names = archive.namelist()
        if sorted(names) != ["checkpoint.sha256", "checkpoint.tar.gz"]:
            raise ValueError("Unexpected ZIP member inventory")
        if archive.getinfo("checkpoint.sha256").file_size > 1024:
            raise ValueError("Oversized checkpoint checksum member")
        checksum = archive.read("checkpoint.sha256")
        fields = checksum.decode().split()
        if (len(fields) != 2 or re.fullmatch(r"[0-9a-f]{64}", fields[0]) is None or
                fields[1] not in ("checkpoint.tar.gz", "*checkpoint.tar.gz")):
            raise ValueError("Malformed checkpoint checksum")
        expected = fields[0]
        with archive.open("checkpoint.tar.gz") as stream:
            actual = digest(stream)
        if actual != expected:
            raise ValueError("Checkpoint checksum mismatch")
        destination = Path("native-interior-cache-inspection-d032")
        initial = {"producer-run.json": encoded(run), "artifact.json": encoded(artifact),
                   "checkpoint.sha256": checksum}
        with archive.open("checkpoint.tar.gz") as stream:
            report = inspect_tar(stream, destination, initial)
    report.update(producer_run=RUN, attempt=1, source_commit=SOURCE, artifact_id=ARTIFACT,
                  artifact_zip_sha256=zip_hash, checkpoint_tar_sha256=actual,
                  inspector_checkout=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip())
    raw_report = encoded(report)
    total = report["exported_bytes_before_report"] + len(raw_report)
    if total > MAX_EXPORT:
        raise ValueError("Diagnostic report exceeds total bounded export")
    with (destination / "inspection.json").open("xb") as output:
        output.write(raw_report)
    print(json.dumps({"manifest_sha256": report["manifest_sha256"],
                      "listed_files": report["listed_files"],
                      "exported_metadata_files": len(report["exported_metadata"]),
                      "omitted_metadata_files": len(report["omitted_metadata"]),
                      "total_export_bytes": total,
                      "acceptance": "cache-discovery-only"}, indent=2))


if __name__ == "__main__":
    main()
