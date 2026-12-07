#!/usr/bin/env python3
"""Prepare an immutable proof checkout and separately identified external controls."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
from ci_common import BASE, REPO, BUILD, TOOLCHAIN, BINARY_SHA, SOURCE_HEAD, SPEC, SCRIPTS
from ci_common import EVIDENCE, WORKFLOW, guard, require, sha, blob, write_json

ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst"
ARCHIVE_SHA = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ARCHIVE_BYTES = 607649028


def main():
    event = guard(False)
    require(not BASE.exists() and not TOOLCHAIN.parent.exists(), "Refusing an existing logical workspace/toolchain")
    proof = Path(os.environ["F409_PROOF_CHECKOUT"]).resolve()
    require(subprocess.check_output(["git", "-C", str(proof), "rev-parse", "HEAD"], text=True).strip()
            == SOURCE_HEAD, "Separate proof checkout differs from the immutable pin")
    subprocess.run(["sudo", "install", "-d", "-o", str(os.getuid()), "-g", str(os.getgid()),
                    str(BASE), str(TOOLCHAIN.parent)], check=True)
    BUILD.mkdir()
    EVIDENCE.mkdir()
    write_json(BASE / ".f409-qualified-owned.json", {"run_id": os.environ["GITHUB_RUN_ID"],
               "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "source_commit": SOURCE_HEAD})
    removed = []
    for value in ("/usr/share/dotnet", "/usr/local/lib/android", "/opt/ghc", "/usr/local/.ghcup",
                  "/usr/share/swift", "/opt/hostedtoolcache/CodeQL"):
        if shutil.disk_usage(BASE).free >= 24_000_000_000:
            break
        if Path(value).exists():
            subprocess.run(["sudo", "rm", "-rf", "--", value], check=True)
            removed.append(value)
    write_json(BUILD / "disk-preflight.json", {"removed_unused_hosted_sdks": removed,
               "free_bytes": shutil.disk_usage(BASE).free, "required_free_bytes": 24_000_000_000})
    require(shutil.disk_usage(BASE).free >= 24_000_000_000, "Insufficient disposable runner disk")
    subprocess.run(["git", "-C", str(proof), "worktree", "add", "--detach", str(REPO), SOURCE_HEAD], check=True)
    controls = json.loads((SCRIPTS / "control-files.json").read_text())["files"]
    for name in [*controls, "control-files.json"]:
        shutil.copyfile(SCRIPTS / name, BUILD / name)
    shutil.copyfile(SCRIPTS / "ImportHeaders.lean.txt", BUILD / "ImportHeaders.lean")
    shutil.copyfile(SCRIPTS / "targets.txt", BUILD / "new-targets.txt")
    archive = BASE / "lean-4.36.0-linux.tar.zst"
    subprocess.run(["curl", "--fail", "--location", "--retry", "4", "--connect-timeout", "30",
                    "--max-time", "900", "--output", str(archive), ARCHIVE_URL], check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and sha(archive) == ARCHIVE_SHA, "Official compiler archive differs")
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(TOOLCHAIN.parent)], check=True)
    require(sha(TOOLCHAIN / "bin/lean") == BINARY_SHA, "Installed compiler differs")
    archive.unlink()
    workflow_sha = os.environ["GITHUB_WORKFLOW_SHA"]
    raw = subprocess.check_output(["gh", "api", f"repos/{SPEC['repository']}/contents/{WORKFLOW}?ref={workflow_sha}"])
    response = json.loads(raw)
    require(response["path"] == WORKFLOW and response["encoding"] == "base64", "Executed workflow response differs")
    data = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    executed = EVIDENCE / "executed-workflow.yml"
    executed.write_bytes(data)
    require(blob(executed) == response["sha"], "Executed workflow Git blob differs")
    expected_workflow = Path(os.environ["F409_HELPER_ROOT"]) / WORKFLOW
    require(data == expected_workflow.read_bytes(), "Executed workflow differs from exact helper source")
    (EVIDENCE / "executed-workflow-response.json").write_bytes(raw)
    identity = {"repository": SPEC["repository"], "source_commit": SOURCE_HEAD,
                "requested_source_commit": SOURCE_HEAD, "control_path": WORKFLOW,
                "control_commit": workflow_sha, "helper_head": event["pull_request"]["head"]["sha"],
                "event_commit": os.environ["GITHUB_SHA"], "control_blob_sha": response["sha"],
                "control_sha256": sha(executed), "run_id": os.environ["GITHUB_RUN_ID"],
                "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "workflow_ref": os.environ["GITHUB_WORKFLOW_REF"],
                "control_driver": SPEC["control_driver"], "actual_driver_path": str(BUILD / "common_ci.py"),
                "validator_sha256": sha(BUILD / "validate.py"), "tracked_proof_driver_blob": blob(REPO / "tools/lean/ci.py"),
                "acceptance": "identity only; no proof or dependency acceptance"}
    write_json(EVIDENCE / "executed-workflow-identity.json", identity)
    write_json(BUILD / "ci-prepare.json", {"schema": "f409-base-qualified-preparation/v1", **identity,
               "compiler_sha256": BINARY_SHA, "toolchain_archive_sha256": ARCHIVE_SHA,
               "logical_base": str(BASE), "logical_repo": str(REPO), "logical_lean": str(TOOLCHAIN / "bin/lean")})
    print("Prepared immutable proof and separately pinned external controls", flush=True)


if __name__ == "__main__":
    main()
