#!/usr/bin/env python3
"""Prepare the exact source/configuration checkout and verified Lean compiler."""

import json
import os
from pathlib import Path
import shutil
import subprocess

from ci_common import BASE, REPO, BUILD, TOOLCHAIN, SOURCE_HEAD, BINARY_SHA, SCRIPTS, SPEC
from ci_common import guard, require, sha, write_json

ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst"
ARCHIVE_SHA = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ARCHIVE_BYTES = 607649028


def main():
    guard(prepared=False)
    require(not BASE.exists(), "Refusing an existing disposable workspace")
    proof = Path(os.environ["GITHUB_WORKSPACE"]) / "proof"
    require(not proof.is_symlink() and subprocess.check_output(
        ["git", "-C", str(proof), "rev-parse", "HEAD"], text=True).strip() == SOURCE_HEAD,
        "Expected the exact immutable proof/configuration checkout")
    BASE.mkdir()
    BUILD.mkdir()
    TOOLCHAIN.parent.mkdir()
    write_json(BASE / ".trine-external-owned.json", {
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "source_commit": SOURCE_HEAD})
    removed = []
    # This matches the established official-cache bootstrap disk preflight.
    # These are unused SDKs of this fresh disposable hosted runner only.
    for path in ("/usr/share/dotnet", "/usr/local/lib/android", "/opt/ghc",
                 "/usr/local/.ghcup", "/usr/share/swift", "/opt/hostedtoolcache/CodeQL"):
        if shutil.disk_usage(BASE).free >= 24_000_000_000:
            break
        if Path(path).exists():
            subprocess.run(["sudo", "rm", "-rf", "--", path], check=True)
            removed.append(path)
    write_json(BUILD / "disk-preflight.json", {
        "removed_unused_hosted_sdks": removed, "free_bytes": shutil.disk_usage(BASE).free,
        "required_free_bytes": 24_000_000_000})
    require(shutil.disk_usage(BASE).free >= 24_000_000_000, "Insufficient disposable runner disk")
    subprocess.run(["git", "-C", str(proof), "worktree", "add", "--detach", str(REPO), SOURCE_HEAD],
                   check=True)
    require({name: sha(REPO / name) for name in SPEC["configuration_files"]}
            == SPEC["configuration_files"], "Frozen root configurations differ")
    archive = BASE / "lean-4.36.0-linux.tar.zst"
    subprocess.run(["curl", "--fail", "--location", "--retry", "4", "--connect-timeout", "30",
                    "--max-time", "900", "--output", str(archive), ARCHIVE_URL], check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and sha(archive) == ARCHIVE_SHA,
            "Official Lean archive hash/size mismatch")
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(TOOLCHAIN.parent)], check=True)
    require(sha(TOOLCHAIN / "bin/lean") == BINARY_SHA, "Installed Lean binary mismatch")
    archive.unlink()
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    write_json(BUILD / "ci-prepare.json", {
        "schema": "jain-trine-external-preparation/v1", "source_commit": SOURCE_HEAD,
        "helper_commit": event["pull_request"]["head"]["sha"],
        "workflow_sha": os.environ.get("CONSERVATION_CI_WORKFLOW_SHA"),
        "configurations": SPEC["configuration_files"], "toolchain_archive_sha256": ARCHIVE_SHA,
        "toolchain_archive_bytes": ARCHIVE_BYTES, "compiler_sha256": BINARY_SHA,
        "helper_files": {str(p.relative_to(SCRIPTS)): sha(p)
                         for p in sorted(SCRIPTS.iterdir()) if p.is_file()},
        "scope": "Exact official toolchain and external cache setup; no project proof compilation."})
    guard()


if __name__ == "__main__":
    main()
