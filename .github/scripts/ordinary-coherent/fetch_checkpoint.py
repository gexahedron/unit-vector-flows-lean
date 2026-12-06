"""Authenticate and safely extract the one immutable inherited proof checkpoint."""

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tarfile
import zipfile

from ci_common import BASE, BUILD, METADATA, CHECKPOINT, SPEC, guard, require, sha, write_json


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/gexahedron/unit-vector-flows-lean/" + path], text=True))


def safe_relative(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name, "Unsafe checkpoint path: " + name)
    return p


def checked_json(path):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate checkpoint JSON key")
            value[key] = item
        return value
    def invalid(value):
        raise ValueError("Non-finite checkpoint JSON value: " + value)
    return json.loads(path.read_text(), object_pairs_hook=unique, parse_constant=invalid)


def main():
    guard()
    pin = SPEC["checkpoint"]
    require(pin["metadata_binding"] == "authenticated-outer-zip/v1"
            and pin["repository"] == "gexahedron/unit-vector-flows-lean"
            and type(pin["archive_bytes"]) is int and 0 < pin["archive_bytes"] < 1_000_000_000
            and re.fullmatch(r"[0-9a-f]{64}", pin["archive_sha256"]),
            "An exact immutable outer checkpoint identity is required")
    require(not METADATA.exists(), "Refusing existing checkpoint metadata destination")
    METADATA.mkdir()
    provider = api(f"actions/artifacts/{pin['artifact_id']}")
    run = api(f"actions/runs/{pin['run_id']}")
    require(provider["id"] == pin["artifact_id"] and not provider["expired"]
            and provider["size_in_bytes"] == pin["archive_bytes"]
            and provider["digest"] == "sha256:" + pin["archive_sha256"]
            and provider["workflow_run"]["id"] == pin["run_id"]
            and provider["workflow_run"]["head_sha"] == pin["head_sha"]
            and provider["workflow_run"]["repository_id"] == pin["repository_id"]
            and provider["workflow_run"]["head_repository_id"] == pin["repository_id"],
            "Original checkpoint provider mismatch")
    require(run["id"] == pin["run_id"] and run["head_sha"] == pin["head_sha"]
            and run["run_attempt"] == pin["run_attempt"]
            and run["repository"]["full_name"] == pin["repository"]
            and run["repository"]["id"] == pin["repository_id"]
            and run["status"] == "completed" and run["conclusion"] == pin["run_conclusion"]
            and pin["run_conclusion"] in {"success", "failure", "cancelled", "timed_out"},
            "Checkpoint producer conclusion differs from its explicit immutable pin")
    write_json(METADATA / "provider.json", provider)
    write_json(METADATA / "provider-run.json", run)
    archive = BASE / "original-checkpoint.zip"
    with archive.open("xb") as output:
        subprocess.run(["gh", "api", f"repos/gexahedron/unit-vector-flows-lean/actions/artifacts/{pin['artifact_id']}/zip"],
                       stdout=output, check=True)
    require(archive.stat().st_size == pin["archive_bytes"] and sha(archive) == pin["archive_sha256"],
            "Original checkpoint ZIP bytes differ")
    # Every metadata byte read below is bound by the exact provider-authenticated
    # outer ZIP digest. Inner digests are authenticated data, not guessed pins.
    names = {"archive.json", "inventory.json", "project-checkpoint.tar.gz"}
    with zipfile.ZipFile(archive) as source:
        members = source.infolist()
        require(len(members) == len(names) and {m.filename for m in members} == names,
                "Unexpected checkpoint ZIP members")
        for member in members:
            safe_relative(member.filename)
            require(not member.is_dir() and stat.S_IFMT(member.external_attr >> 16) in {0, stat.S_IFREG},
                    "Unsafe ZIP member type")
            limit = {"archive.json": 65536, "inventory.json": 64 * 1024 * 1024,
                     "project-checkpoint.tar.gz": pin["tar_bytes"]}[member.filename]
            require(0 < member.file_size <= limit, "Checkpoint ZIP member exceeds its bound")
            if member.filename == "project-checkpoint.tar.gz":
                require(member.file_size == pin["tar_bytes"], "Checkpoint tar member size differs")
            with source.open(member) as reader, (METADATA / member.filename).open("xb") as output:
                shutil.copyfileobj(reader, output, length=1024 * 1024)
    recorded = checked_json(METADATA / "archive.json")
    require(recorded["schema"] == "jain-project-checkpoint-archive/v1"
            and recorded["archive_bytes"] == pin["tar_bytes"]
            and recorded["modules"] == pin["module_count"]
            and recorded["uncompressed_bytes"] == pin["uncompressed_bytes"]
            and recorded["export_run_id"] == str(pin["run_id"])
            and recorded["producer_marker"] == SPEC["restore_marker"]
            and type(recorded["files"]) is int and 0 < recorded["files"] <= 50000,
            "Authenticated checkpoint archive metadata differs")
    inventory_sha, tar_sha = recorded["inventory_sha256"], recorded["archive_sha256"]
    require(all(isinstance(d, str) and re.fullmatch(r"[0-9a-f]{64}", d) for d in (inventory_sha, tar_sha)),
            "Authenticated inner checkpoint digests are malformed")
    require(sha(METADATA / "inventory.json") == inventory_sha, "Checkpoint inventory digest differs")
    inventory = checked_json(METADATA / "inventory.json")
    tarpath = METADATA / "project-checkpoint.tar.gz"
    require(tarpath.stat().st_size == pin["tar_bytes"] and sha(tarpath) == tar_sha, "Checkpoint tar bytes differ")
    require(inventory["schema"] == "jain-transferable-project-checkpoint/v1"
            and inventory["repository"] == pin["repository"]
            and inventory["logical_base"] == str(CHECKPOINT)
            and inventory["producer_marker"] == SPEC["restore_marker"]
            and inventory["export"]["run_id"] == str(pin["run_id"])
            and inventory["export"]["run_attempt"] == str(pin["run_attempt"])
            and inventory["export"]["head_sha"] == pin["head_sha"]
            and inventory["uncompressed_bytes"] == pin["uncompressed_bytes"],
            "Authenticated checkpoint inventory identity differs")
    require(len(inventory["files"]) == recorded["files"]
            and len(inventory["accepted_modules"]) == pin["module_count"],
            "Checkpoint inventory counts differ")
    seen, total, metadata_seen = set(), 0, False
    with tarfile.open(tarpath, mode="r|gz") as source:
        for member in source:
            rel = safe_relative(member.name)
            if member.name == "inventory.json":
                require(member.isfile() and not metadata_seen and seen == set(inventory["files"])
                        and member.size == (METADATA / "inventory.json").stat().st_size,
                        "Unexpected appended checkpoint inventory member")
                digest = hashlib.sha256()
                with source.extractfile(member) as reader:
                    for block in iter(lambda: reader.read(1024 * 1024), b""):
                        digest.update(block)
                require(digest.hexdigest() == inventory_sha,
                        "Appended inventory differs from the authenticated outer inventory")
                metadata_seen = True
                continue
            require(member.isfile() and member.name not in seen and member.name in inventory["files"],
                    "Unsafe, duplicate or unlisted checkpoint tar member")
            entry = inventory["files"][member.name]
            require(type(entry["bytes"]) is int and member.size == entry["bytes"]
                    and 0 <= member.size <= pin["uncompressed_bytes"] - total,
                    "Checkpoint tar member size differs or exceeds the total bound")
            target = CHECKPOINT / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            require(target.resolve().is_relative_to(CHECKPOINT), "Checkpoint path escaped extraction root")
            with source.extractfile(member) as reader, target.open("xb") as output:
                shutil.copyfileobj(reader, output, length=1024 * 1024)
            require(sha(target) == entry["sha256"], "Checkpoint member bytes differ: " + member.name)
            seen.add(member.name)
            total += member.size
    require(seen == set(inventory["files"]) and total == pin["uncompressed_bytes"] and metadata_seen,
            "Incomplete checkpoint extraction or missing authenticated final inventory")
    write_json(BUILD / "checkpoint-adoption.json", {
        "schema": "jain-ordinary-coherent-checkpoint-transport/v2", "provider": provider,
        "metadata_binding": pin["metadata_binding"], "provider_run_attempt": pin["run_attempt"],
        "provider_run_conclusion": pin["run_conclusion"],
        "archive_sha256": pin["archive_sha256"], "archive_metadata_sha256": sha(METADATA / "archive.json"),
        "inventory_sha256": inventory_sha, "tar_sha256": tar_sha,
        "files_verified": len(seen), "uncompressed_bytes": total,
        "appended_inventory_sha256": inventory_sha, "total_regular_members": len(seen) + 1,
        "scope": "Authenticated transport only. The strict source-replay consumer must still validate every adopted receipt, log, source/import closure and all six outputs."})
    require(json.loads((BUILD / "ci-cache-pin.json").read_text()) == SPEC["restore_marker"], "Inherited producer marker differs")
    archive.unlink()
    tarpath.unlink()
    guard()


if __name__ == "__main__":
    main()
