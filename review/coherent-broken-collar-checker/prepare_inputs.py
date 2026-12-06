#!/usr/bin/env python3
"""Prepare pinned read-only inputs for the independent archive checker.

No proof compiler, Lake configuration, project script, or package script runs here.
Every checkout is public and detached at its explicit reviewed commit.
"""
import json
import os
import pathlib
import subprocess
import sys

import check_archive as C

ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst"
ARCHIVE_BYTES = 607649028


def run(args):
    subprocess.run([str(x) for x in args], check=True)


def checkout(destination, repository, commit):
    C.require(not destination.exists(), "Fresh checkout destination required")
    C.require(C.re.fullmatch(r"[0-9a-f]{40}", commit), "Immutable source commit required")
    run(["git", "init", "--quiet", destination])
    run(["git", "-C", destination, "remote", "add", "origin", "https://github.com/" + repository + ".git"])
    run(["git", "-C", destination, "fetch", "--depth=1", "--no-tags", "origin", commit])
    run(["git", "-C", destination, "-c", "core.hooksPath=/dev/null", "checkout", "--detach", "--quiet", commit])
    C.require(C.git_command(destination, "rev-parse", "HEAD").decode().strip() == commit,
              "Pinned checkout HEAD mismatch")


def main():
    parser = C.argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    args = parser.parse_args()
    C.require(os.environ.get("GITHUB_ACTIONS") == "true" and
              os.environ.get("GITHUB_REPOSITORY") == C.REPOSITORY and
              os.environ.get("GITHUB_EVENT_NAME") == "pull_request" and
              os.environ.get("GITHUB_HEAD_REF") == "codex/coherent-broken-collar-review-20261206-6f8b" and
              os.environ.get("GITHUB_BASE_REF") == "main",
              "Run only in this isolated owned hosted review job")
    event = C.read_json(pathlib.Path(os.environ["GITHUB_EVENT_PATH"]))
    C.require(event["pull_request"]["head"]["repo"]["full_name"] == C.REPOSITORY,
              "Only the same-repository owned branch is allowed")
    pin = C.read_json(args.pin)
    C.validate_pin(pin)
    work = args.work.absolute()
    C.require(not work.exists(), "Refusing an existing review workspace")
    work.mkdir(parents=True)
    project = work / "project"
    packages = work / "packages"
    compiler_parent = work / "compiler"
    packages.mkdir()
    compiler_parent.mkdir()
    checkout(project, C.REPOSITORY, pin["source_commit"])
    run(["git", "-C", project, "fetch", "--depth=1", "--no-tags", "origin", C.BASELINE])
    C.git_inventory(project, C.BASELINE)
    for name, (repository, commit) in C.PINS.items():
        checkout(packages / name, repository, commit)

    archive = work / "lean-4.36.0-linux.tar.zst"
    run(["curl", "--fail", "--location", "--silent", "--show-error", "--retry", "4",
         "--connect-timeout", "30", "--max-time", "900", "--output", archive, ARCHIVE_URL])
    C.require(archive.stat().st_size == ARCHIVE_BYTES and C.sha_file(archive) == C.ARCHIVE_SHA,
              "Official compiler archive byte count or SHA256 mismatch")
    run(["tar", "--zstd", "-xf", archive, "-C", compiler_parent])
    compiler = compiler_parent / "lean-4.36.0-linux"
    C.require(C.sha_file(compiler / "bin/lean") == C.BINARY_SHA and
              (compiler / "src/lean").is_dir() and (compiler / "lib/lean").is_dir(),
              "Official compiler source/binary foundation mismatch")
    archive.unlink()
    record = {
        "schema": "coherent-broken-collar-independent-inputs/v1",
        "source_commit": pin["source_commit"], "baseline_commit": C.BASELINE,
        "package_commits": {name: commit for name, (_, commit) in C.PINS.items()},
        "official_compiler_archive_bytes": ARCHIVE_BYTES,
        "official_compiler_archive_sha256": C.ARCHIVE_SHA,
        "compiler_binary_sha256": C.BINARY_SHA,
        "scope": "Source checkouts and authenticated official builtin foundation only; no proof compilation or acceptance."
    }
    (work / "input-preparation.json").write_bytes(C.json_bytes(record))
    print(json.dumps(record, sort_keys=True))


if __name__ == "__main__":
    main()
