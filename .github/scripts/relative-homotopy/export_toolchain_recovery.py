#!/usr/bin/env python3
"""Transport only: copy official Lean/Std artifacts for isolated local diagnostics."""
import gzip
import json
import os
from pathlib import Path
import stat
import subprocess
import tarfile

from ci_common import BASE, BUILD, TOOLCHAIN, SOURCE_HEAD, BINARY_SHA, SCRIPTS
from ci_common import guard, require, sha, write_json
from prepare_ci import ARCHIVE_URL, ARCHIVE_SHA, ARCHIVE_BYTES

ROOTS = ("Lean", "Std")
OUTPUT = BASE / "relative-homotopy-toolchain-recovery"
MAX_FILES = 20000
MAX_UNCOMPRESSED_BYTES = 2_000_000_000
MAX_COMPRESSED_BYTES = 1_000_000_000
PARTS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")


def inventory():
    base = TOOLCHAIN / "lib" / "lean"
    files = {}
    total = 0
    for root in ROOTS:
        start = base / root
        require(start.is_dir() and not start.is_symlink(),
                "Expected physical official toolchain subtree: " + root)
        for directory, dirs, names in os.walk(start, followlinks=False):
            for name in dirs:
                path = Path(directory) / name
                require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                        "No symlink or special directory in official recovery")
            for name in names:
                path = Path(directory) / name
                require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(),
                        "No symlink or special file in official recovery")
                relative = path.relative_to(base).as_posix()
                require(relative.split("/")[0] in ROOTS and ".." not in relative.split("/"),
                        "Unexpected recovery path")
                size = path.stat().st_size
                total += size
                require(len(files) < MAX_FILES and total <= MAX_UNCOMPRESSED_BYTES,
                        "Official recovery inventory exceeds explicit bounds")
                files[relative] = {"bytes": size, "sha256": sha(path)}
    modules = [path[:-len(".olean")] for path in files if path.endswith(".olean")]
    require(modules and all(any(path.startswith(root + "/") for path in modules) for root in ROOTS),
            "Both official module subtrees must be present")
    require(set(files) == {module + suffix for module in modules for suffix in PARTS},
            "Every official module must have exactly the six output parts")
    return dict(sorted(files.items())), total, len(modules)


class BoundedWriter:
    def __init__(self, stream):
        self.stream = stream
        self.bytes_written = 0

    def write(self, data):
        require(self.bytes_written + len(data) <= MAX_COMPRESSED_BYTES,
                "Compressed official recovery exceeds 1 GB limit")
        result = self.stream.write(data)
        self.bytes_written += result
        return result

    def flush(self):
        self.stream.flush()


def main():
    guard()
    preparation = json.loads((BUILD / "ci-prepare.json").read_text())
    require(preparation["toolchain_archive_sha256"] == ARCHIVE_SHA
            and preparation["compiler_sha256"] == BINARY_SHA
            and preparation["proof_source_commit"] == SOURCE_HEAD,
            "Official extraction provenance does not match this run")
    require(not OUTPUT.exists(), "Refuse to overwrite any recovery export")
    files, total, modules = inventory()
    OUTPUT.mkdir()
    archive = OUTPUT / "lean-4.36.0-Lean-Std.tar.gz"
    with archive.open("xb") as stream:
        bounded = BoundedWriter(stream)
        with gzip.GzipFile(filename="", mode="wb", fileobj=bounded,
                           compresslevel=3, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.GNU_FORMAT) as tar:
                for relative, expected in files.items():
                    path = TOOLCHAIN / "lib" / "lean" / relative
                    require(path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"],
                            "Official file changed before packing: " + relative)
                    info = tar.gettarinfo(str(path), arcname=relative)
                    require(info.isfile() and info.size == expected["bytes"],
                            "Recovery tar must contain regular files only")
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o644
                    with path.open("rb") as source:
                        tar.addfile(info, source)
    require(archive.stat().st_size <= MAX_COMPRESSED_BYTES,
            "Compressed official recovery exceeds final size limit")
    require(inventory() == (files, total, modules), "Official files changed during packing")
    guard()
    helper_head = subprocess.check_output(
        ["git", "-C", str(SCRIPTS.parents[2]), "rev-parse", "HEAD"], text=True).strip()
    manifest = {
        "schema": "relative-homotopy-official-toolchain-recovery/v1",
        "scope": "Transport of official Lean/Std builtins only; no project proof acceptance or cache receipt authority.",
        "repository": os.environ["GITHUB_REPOSITORY"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "helper_commit": helper_head,
        "proof_source_commit": SOURCE_HEAD,
        "compiler_sha256": BINARY_SHA,
        "official_release": "v4.36.0",
        "official_archive_url": ARCHIVE_URL,
        "official_archive_bytes": ARCHIVE_BYTES,
        "official_archive_sha256": ARCHIVE_SHA,
        "subtrees": list(ROOTS),
        "file_count": len(files),
        "module_count": modules,
        "uncompressed_bytes": total,
        "archive_name": archive.name,
        "archive_bytes": archive.stat().st_size,
        "archive_sha256": sha(archive),
        "bounds": {"files": MAX_FILES, "uncompressed_bytes": MAX_UNCOMPRESSED_BYTES,
                   "compressed_bytes": MAX_COMPRESSED_BYTES},
        "files": files}
    inventory_path = OUTPUT / "inventory.json"
    write_json(inventory_path, manifest)
    summary = {key: value for key, value in manifest.items() if key != "files"}
    summary["inventory_sha256"] = sha(inventory_path)
    write_json(OUTPUT / "summary.json", summary)
    print("RELATIVE_HOMOTOPY_OFFICIAL_TOOLCHAIN_RECOVERY " + json.dumps(summary, sort_keys=True),
          flush=True)


if __name__ == "__main__":
    main()
