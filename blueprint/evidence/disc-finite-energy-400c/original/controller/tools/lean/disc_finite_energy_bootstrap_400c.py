#!/usr/bin/env python3
"""Restore one pinned official main checkpoint; retain small transport provenance.

This helper never accepts proofs. The unchanged ci.py restore validates every
archive member before mutation, and the scoped build still freshly checks all
seven owned/audit roots. There are deliberately no configurable producer pins.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

CONTROLLER = Path(__file__).resolve().parents[2]
HERE = CONTROLLER.parent / "proof" / "tools" / "lean"
CONSUMER_SOURCE = "6175012ae6b01fb52804d20e94477d6dfb6109e8"
spec = importlib.util.spec_from_file_location("jain_common_ci_bootstrap", HERE / "ci.py")
ci = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(ci)

HELPER_PATH = "tools/lean/disc_finite_energy_bootstrap_400c.py"
PROVENANCE_NAME = "portable-bootstrap-400c"
SCHEMA = "disc-finite-energy-portable-restore-400c/v1"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
RUN_ID = 48169698680
ATTEMPT = 1
SOURCE = "8dff0128950400292d98f16e584be93e058ac31e"
WORKFLOW = ".github/workflows/lean-ci.yml"
ARTIFACT_ID = 16223281123
ARTIFACT_NAME = "lean-checkpoint-1"
ARTIFACT_BYTES = 3599096777
ARTIFACT_DIGEST = "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
ARCHIVE_SHA256 = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
ARCHIVE_BYTES = 3599096419
CHECKPOINT_FILES = 101476
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
CONFIGURATION = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
PROVENANCE_FILES = (
    "run.json", "artifacts.json", "artifact.json", "checkpoint.json",
    "download.log", "restore-command.json", "restore.log", "receipt.json",
)


def require_success(result: subprocess.CompletedProcess, log: Path) -> None:
    if result.returncode:
        # A failed restore skips the owned build and its evidence step. Preserve
        # the concrete diagnostic in the job log without printing credentials.
        with log.open("rb") as stream:
            stream.seek(max(0, log.stat().st_size - 64 * 1024))
            tail = stream.read().decode(errors="replace")
        print(f"Failed checkpoint operation; final log bytes from {log.name}:\n{tail}",
              file=sys.stderr, flush=True)
        result.check_returncode()


def validate_run(run: dict) -> None:
    expected = {"id": RUN_ID, "run_attempt": ATTEMPT, "head_sha": SOURCE,
                "head_branch": "main", "event": "push", "path": WORKFLOW,
                "status": "completed", "conclusion": "success"}
    if any(run.get(key) != value for key, value in expected.items()):
        raise ValueError("Pinned official checkpoint producer does not match")
    if any(run.get(key, {}).get("full_name") != REPOSITORY
           for key in ("repository", "head_repository")):
        raise ValueError("Checkpoint producer repository does not match")


def validate_artifact(listing: dict) -> dict:
    rows = listing.get("artifacts", [])
    if listing.get("total_count") != len(rows):
        raise ValueError("Checkpoint artifact listing is incomplete")
    matches = [row for row in rows if row.get("name") == ARTIFACT_NAME]
    if len(matches) != 1:
        raise ValueError("Checkpoint artifact name is missing or ambiguous")
    artifact = matches[0]
    expected = {"id": ARTIFACT_ID, "name": ARTIFACT_NAME, "expired": False,
                "size_in_bytes": ARTIFACT_BYTES, "digest": ARTIFACT_DIGEST}
    if any(artifact.get(key) != value for key, value in expected.items()):
        raise ValueError("Pinned checkpoint artifact does not match")
    producer = artifact.get("workflow_run", {})
    if any(producer.get(key) != value for key, value in {
        "id": RUN_ID, "head_sha": SOURCE, "head_branch": "main",
        "repository_id": 1477884363, "head_repository_id": 1477884363,
    }.items()):
        raise ValueError("Checkpoint artifact producer does not match")
    return artifact


def validate_identity(identity: dict) -> None:
    if (identity.get("schema") != ci.SCHEMA
            or identity.get("platform") != "Linux"
            or identity.get("architecture") != "x86_64"
            or identity.get("compiler_sha256") != COMPILER_SHA256
            or identity.get("configuration") != CONFIGURATION
            or ci.abi_key(identity) != ABI):
        raise ValueError("Current compiler/configuration is not the pinned checkpoint ABI")


def validate_marker(marker: dict, identity: dict) -> None:
    expected_producer = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN_ID),
        "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_WORKFLOW_SHA": SOURCE,
        "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": SOURCE,
    }
    if (marker.get("schema") != ci.SCHEMA or marker.get("identity") != identity
            or marker.get("source_commit") != SOURCE
            or marker.get("producer") != expected_producer
            or marker.get("acceptance") != "cache-and-progress-only"):
        raise ValueError("Checkpoint marker source/producer/identity does not match")
    inventory = marker.get("files_sha256")
    if (not isinstance(inventory, dict) or len(inventory) != CHECKPOINT_FILES
            or any(not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value)
                   for value in inventory.values())):
        raise ValueError("Checkpoint marker inventory does not match")


def read_marker(archive: Path, destination: Path, identity: dict) -> dict:
    if archive.stat().st_size != ARCHIVE_BYTES or ci.digest(archive) != ARCHIVE_SHA256:
        raise ValueError("Pinned checkpoint archive checksum/size mismatch")
    # pack writes the marker first. Streaming avoids a second full archive scan
    # merely to retain this small original record; ci.py restore scans it fully.
    with tarfile.open(archive, "r|gz") as tar:
        member = tar.next()
        if (member is None or member.name != "checkpoint.json" or not member.isfile()
                or member.size > 64 * 1024**2):
            raise ValueError("Checkpoint does not begin with its bounded regular marker")
        original = tar.extractfile(member).read()
    marker = json.loads(original)
    validate_marker(marker, identity)
    destination.write_bytes(original)
    return marker


def read_saved_provenance(directory: Path, identity: dict, consumer_source: str) -> dict:
    """Recheck small provenance before the owned evidence exporter includes it."""
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("Portable restore provenance directory is missing or a symlink")
    if {p.name for p in directory.iterdir()} != set(PROVENANCE_FILES):
        raise ValueError("Portable restore provenance file set is incomplete or unexpected")
    if any(not (directory / name).is_file() or (directory / name).is_symlink()
           for name in PROVENANCE_FILES):
        raise ValueError("Portable restore provenance must contain regular files")
    read = lambda name: json.loads((directory / name).read_text())
    validate_identity(identity)
    validate_run(read("run.json"))
    if validate_artifact(read("artifacts.json")) != read("artifact.json"):
        raise ValueError("Saved checkpoint artifact does not match the official listing")
    validate_marker(read("checkpoint.json"), identity)
    receipt, command = read("receipt.json"), read("restore-command.json")
    expected = {
        "schema": SCHEMA, "status": "restored", "repository": REPOSITORY,
        "run_id": RUN_ID, "run_attempt": ATTEMPT, "source_commit": SOURCE,
        "workflow_path": WORKFLOW, "artifact_id": ARTIFACT_ID,
        "artifact_name": ARTIFACT_NAME, "artifact_digest": ARTIFACT_DIGEST,
        "artifact_bytes": ARTIFACT_BYTES, "archive_sha256": ARCHIVE_SHA256,
        "archive_bytes": ARCHIVE_BYTES, "checkpoint_files": CHECKPOINT_FILES,
        "checkpoint_sha256": ci.digest(directory / "checkpoint.json"),
        "identity": identity, "abi_key": ABI, "actions_cache_matched_key": "",
        "consumer_source_commit": consumer_source, "restore_exit_code": 0,
        "restore_log_sha256": ci.digest(directory / "restore.log"),
        "restore_command_sha256": ci.digest(directory / "restore-command.json"),
        "download_exit_code": 0, "download_log_sha256": ci.digest(directory / "download.log"),
    }
    if any(receipt.get(key) != value for key, value in expected.items()):
        raise ValueError("Portable restore receipt does not match its provenance")
    argv = command.get("argv", [])
    if (len(argv) != 10 or not argv[1].endswith("/tools/lean/ci.py")
            or argv[2] != "--repo" or argv[4] != "--state" or argv[6] != "restore"
            or argv[-2:] != ["--sha256", ARCHIVE_SHA256]
            or argv[1] != str(Path(argv[3]) / "tools/lean/ci.py")
            or command.get("cwd") != argv[3]
            or Path(argv[7]).parent.parent != Path(argv[5])
            or Path(argv[7]).name != "checkpoint.tar.gz"):
        raise ValueError("Portable restore command differs from the fixed common checker")
    if (command.get("exit_code") != 0
            or command.get("log_sha256") != receipt["restore_log_sha256"]):
        raise ValueError("Portable restore command did not complete successfully")
    expected_log = f"Restored {CHECKPOINT_FILES} cache/progress files; proof acceptance remains separate."
    if expected_log not in (directory / "restore.log").read_text():
        raise ValueError("Portable restore log lacks the common checker's completion")
    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci"))
    args = parser.parse_args()
    repo, state = args.repo.resolve(), args.state.resolve()
    if os.environ.get("RESTORED_ACTIONS_CACHE_KEY") != "":
        raise ValueError("Portable fallback requires an explicitly empty matched Actions cache key")
    source = ci.output(["git", "rev-parse", "HEAD"], repo)
    if (os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("GITHUB_REPOSITORY") != REPOSITORY
            or source != CONSUMER_SOURCE
            or os.environ.get("PROOF_SHA") != source
            or os.environ.get("GITHUB_SHA") != ci.output(["git", "rev-parse", "HEAD"], CONTROLLER)):
        raise ValueError("Portable fallback requires the exact hosted consumer source")
    identity = ci.identity(repo)
    validate_identity(identity)
    state.mkdir(parents=True, exist_ok=True)
    provenance = state / PROVENANCE_NAME
    provenance.mkdir(exist_ok=False)
    for name, endpoint in (
        ("run.json", f"repos/{REPOSITORY}/actions/runs/{RUN_ID}/attempts/{ATTEMPT}"),
        ("artifacts.json", f"repos/{REPOSITORY}/actions/runs/{RUN_ID}/artifacts?per_page=100"),
    ):
        original = subprocess.check_output(["gh", "api", endpoint], cwd=repo)
        (provenance / name).write_bytes(original)
    validate_run(json.loads((provenance / "run.json").read_text()))
    artifact = validate_artifact(json.loads((provenance / "artifacts.json").read_text()))
    ci.write_json(provenance / "artifact.json", artifact)
    with tempfile.TemporaryDirectory(prefix="portable-download-400c-", dir=state) as directory:
        download = ["gh", "run", "download", str(RUN_ID), "--repo", REPOSITORY,
                    "--name", ARTIFACT_NAME, "--dir", directory]
        with (provenance / "download.log").open("w") as log:
            result = subprocess.run(download, cwd=repo, stdout=log, stderr=subprocess.STDOUT)
        require_success(result, provenance / "download.log")
        archive = Path(directory) / "checkpoint.tar.gz"
        if (Path(directory) / "checkpoint.sha256").read_text().split()[0] != ARCHIVE_SHA256:
            raise ValueError("Producer checksum sidecar differs from the fixed archive checksum")
        read_marker(archive, provenance / "checkpoint.json", identity)
        restore = [sys.executable, str(HERE / "ci.py"), "--repo", str(repo),
                   "--state", str(state), "restore", str(archive), "--sha256", ARCHIVE_SHA256]
        with (provenance / "restore.log").open("w") as log:
            result = subprocess.run(restore, cwd=repo, stdout=log, stderr=subprocess.STDOUT)
        command = {"argv": restore, "cwd": str(repo), "exit_code": result.returncode,
                   "log_sha256": ci.digest(provenance / "restore.log")}
        ci.write_json(provenance / "restore-command.json", command)
        require_success(result, provenance / "restore.log")
        receipt = {
            "schema": SCHEMA, "status": "restored", "repository": REPOSITORY,
            "run_id": RUN_ID, "run_attempt": ATTEMPT, "source_commit": SOURCE,
            "workflow_path": WORKFLOW, "artifact_id": ARTIFACT_ID,
            "artifact_name": ARTIFACT_NAME, "artifact_digest": ARTIFACT_DIGEST,
            "artifact_bytes": ARTIFACT_BYTES, "archive_sha256": ARCHIVE_SHA256,
            "archive_bytes": archive.stat().st_size, "checkpoint_files": CHECKPOINT_FILES,
            "checkpoint_sha256": ci.digest(provenance / "checkpoint.json"),
            "identity": identity, "abi_key": ci.abi_key(identity),
            "actions_cache_matched_key": "", "consumer_source_commit": source,
            "download_argv": download, "download_exit_code": 0,
            "download_log_sha256": ci.digest(provenance / "download.log"),
            "restore_exit_code": result.returncode, "restore_log_sha256": command["log_sha256"],
            "restore_command_sha256": ci.digest(provenance / "restore-command.json"),
            "acceptance": "dependency-cache-only-all-owned-roots-still-require-fresh-checks",
        }
        ci.write_json(provenance / "receipt.json", receipt)
        read_saved_provenance(provenance, identity, source)
    print(json.dumps({"status": "restored", "run_id": RUN_ID, "artifact_id": ARTIFACT_ID,
                      "archive_sha256": ARCHIVE_SHA256, "abi_key": ABI,
                      "provenance": str(provenance), "checkpoint_payload_retained": False}))


if __name__ == "__main__":
    main()
