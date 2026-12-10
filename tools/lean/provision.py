#!/usr/bin/env python3
"""Plan or CoW-seed a fresh local Lean workspace. Never confers proof acceptance."""
from __future__ import annotations

import argparse
import ctypes
import functools
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
import time

import ci

SCHEMA = "jain-local-provision-v1"


@functools.lru_cache(maxsize=1)
def darwin_library():
    library = ctypes.CDLL("/usr/lib/libSystem.B.dylib", use_errno=True)
    library.clonefile.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int]
    library.clonefile.restype = ctypes.c_int
    library.renamex_np.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint]
    library.renamex_np.restype = ctypes.c_int
    return library


def git(repo: Path, *args: str) -> str:
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    return subprocess.check_output(
        ["git", "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null", *args],
        cwd=repo, env=env, text=True, stderr=subprocess.PIPE,
    ).strip()


def checkout(path: Path) -> Path:
    path = path.resolve(strict=True)
    if Path(git(path, "rev-parse", "--show-toplevel")).resolve() != path:
        raise ValueError(f"Not a checkout root: {path}")
    return path


def signature(path: Path) -> tuple:
    s = path.lstat()
    value = (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    return (*value, os.readlink(path)) if stat.S_ISLNK(s.st_mode) else value


def inventory(root: Path) -> dict:
    """Only relative file links wholly inside the independently cloned tree."""
    result = {}
    pending = [root]
    while pending:
        path = pending.pop()
        info = signature(path)
        mode = info[2]
        if stat.S_ISLNK(mode):
            target = Path(info[6])
            try:
                resolved = path.resolve(strict=True)
            except (OSError, RuntimeError) as error:
                raise ValueError(f"Seed contains a symlink with an invalid target: {path}") from error
            if target.is_absolute() or not resolved.is_relative_to(root) or not resolved.is_file():
                raise ValueError(f"Seed contains a symlink outside its independent file tree: {path}")
        elif not (stat.S_ISDIR(mode) or stat.S_ISREG(mode)):
            raise ValueError(f"Seed contains a symlink or special file: {path}")
        result[path.relative_to(root).as_posix()] = info
        if stat.S_ISDIR(mode):
            pending.extend(path.iterdir())
    return result


def project_sources(repo: Path) -> dict:
    """All project Lean sources, including untracked files; never cached outputs."""
    result = {}
    def failed(error):
        raise error
    for current, dirs, files in os.walk(repo, followlinks=False, onerror=failed):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", ".lean-ci"}]
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(current) / name
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"Project source must be a regular file: {path}")
            result[path.relative_to(repo).as_posix()] = ci.digest(path)
        for name in dirs:
            if (Path(current) / name).is_symlink():
                raise ValueError(f"Project source directory must not be a symlink: {Path(current) / name}")
    return result


def packages(repo: Path) -> list[dict]:
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    if manifest.get("packagesDir", ".lake/packages") != ".lake/packages":
        raise ValueError("Only the standard .lake/packages directory is supported")
    rows = manifest.get("packages")
    if not isinstance(rows, list):
        raise ValueError("Manifest has no locked package list")
    names = set()
    for row in rows:
        name = row.get("name", "")
        if (row.get("type") != "git" or not name or Path(name).name != name
                or name in {".", ".."} or name in names or not row.get("rev")
                or row.get("subDir") is not None):
            raise ValueError(f"Unsupported or duplicate locked package: {name!r}")
        names.add(name)
        path = repo / ".lake/packages" / name
        if path.is_symlink() or not path.is_dir():
            raise ValueError(f"Missing regular package directory: {path}")
        metadata = path / ".git"
        if not metadata.is_dir() or metadata.is_symlink():
            raise ValueError(f"Package Git metadata must be self-contained: {name}")
        if (Path(git(path, "rev-parse", "--show-toplevel")).resolve() != path.resolve()
                or Path(git(path, "rev-parse", "--absolute-git-dir")).resolve() != metadata.resolve()
                or Path(git(path, "rev-parse", "--path-format=absolute", "--git-common-dir")).resolve()
                != metadata.resolve()):
            raise ValueError(f"Package references external Git metadata: {name}")
        for alternate in ("alternates", "http-alternates"):
            if (metadata / "objects/info" / alternate).exists():
                raise ValueError(f"Package uses external Git object storage: {name}")
        config = subprocess.run(["git", "config", "--local", "--get", "core.worktree"],
                                cwd=path, text=True, capture_output=True)
        if config.returncode != 1:
            raise ValueError(f"Package has a custom Git worktree: {name}")
        if git(path, "rev-parse", "HEAD") != row["rev"]:
            raise ValueError(f"Package revision differs from lock: {name}")
        status = git(path, "status", "--porcelain", "-z", "--untracked-files=all")
        meaningful = [entry for entry in status.split("\0") if entry
                      and not (entry.startswith("?? ") and Path(entry[3:]).name == ".DS_Store")]
        if meaningful:
            raise ValueError(f"Package has modified or untracked sources: {name}")
        ignored_sources = git(path, "ls-files", "--others", "--ignored", "--exclude-standard", "--", "*.lean")
        if any(not p.startswith(".lake/") for p in ignored_sources.splitlines()):
            raise ValueError(f"Package contains ignored Lean sources: {name}")
    return rows


def clone_file(source: Path, target: Path) -> None:
    """APFS CoW only; never silently allocate an ordinary full copy."""
    if platform.system() != "Darwin":
        raise ValueError("CoW provisioning requires macOS/APFS; use local_ci.py from a cold workspace")
    function = darwin_library().clonefile
    # CLONE_NOFOLLOW_ANY | CLONE_ACL: refuse link traversal and retain source ACLs.
    if function(os.fsencode(source), os.fsencode(target), 12):
        error = ctypes.get_errno()
        raise OSError(error, "APFS clone failed; ordinary byte-copy fallback is disabled", str(source))
    shutil.copystat(source, target, follow_symlinks=False)


def publish(stage: Path, destination: Path) -> None:
    """Atomic publication that cannot replace even a competing empty directory."""
    if platform.system() != "Darwin":
        raise ValueError("Exclusive CoW publication currently requires macOS")
    function = darwin_library().renamex_np
    if function(os.fsencode(stage), os.fsencode(destination), 4):  # RENAME_EXCL
        error = ctypes.get_errno()
        raise OSError(error, "Destination appeared or exclusive publication failed", str(destination))


def clone_tree(source: Path, target: Path, before: dict) -> int:
    target.mkdir()
    directories = []
    files = 0
    for relative, info in sorted(before.items(), key=lambda item: (len(Path(item[0]).parts), item[0])):
        src, dst = source / relative, target / relative
        if signature(src) != info:
            raise ValueError(f"Producer changed during provisioning: {src}")
        if stat.S_ISDIR(info[2]):
            if relative != ".":
                dst.mkdir()
            directories.append((src, dst))
        elif stat.S_ISLNK(info[2]):
            dst.symlink_to(info[6])
            shutil.copystat(src, dst, follow_symlinks=False)
        else:
            clone_file(src, dst)
            if signature(src) != info:
                raise ValueError(f"Producer changed while cloning: {src}")
            if dst.stat().st_ino == src.stat().st_ino:
                raise ValueError("A CoW clone must not share a mutable inode")
            files += 1
    for src, dst in reversed(directories):
        shutil.copystat(src, dst, follow_symlinks=False)
    return files


def seed(source: Path, repo: Path, include_project=False, apply=False, producer_idle=False) -> dict:
    source, repo = checkout(source), checkout(repo)
    if source == repo or source in repo.parents or repo in source.parents:
        raise ValueError("Producer and destination must be separate, non-nested checkouts")
    destination = repo / ".lake"
    if destination.exists() or destination.is_symlink():
        raise ValueError("Destination .lake already exists; existing caches are never overwritten")
    state = repo / ".lean-ci"
    if state.is_symlink() or (state.exists() and not state.is_dir()):
        raise ValueError("Destination .lean-ci must be a regular local directory")
    for path in (source / ".lake", source / ".lake/packages"):
        if path.is_symlink() or not path.is_dir():
            raise ValueError(f"Producer cache directory must be local and regular: {path}")
    source_identity, target_identity = ci.identity(source), ci.identity(repo)
    if source_identity != target_identity:
        raise ValueError("Compiler/platform/configuration identity differs")
    locked = packages(source)
    selected = [Path("packages") / p["name"] for p in locked]
    source_fingerprint = None
    if include_project:
        source_fingerprint = project_sources(source)
        if source_fingerprint != project_sources(repo):
            raise ValueError("Project sources differ, including untracked Lean files; seed packages only")
        if not (source / ".lake/build").is_dir():
            raise ValueError("Producer has no project build directory")
        selected.append(Path("build"))
    snapshots = {str(p): inventory(source / ".lake" / p) for p in selected}
    report = {
        "schema": SCHEMA, "status": "plan", "source": str(source), "repo": str(repo),
        "source_commit": git(source, "rev-parse", "HEAD"),
        "destination_commit": git(repo, "rev-parse", "HEAD"),
        "identity": source_identity, "abi_key": ci.abi_key(source_identity),
        "selected": [str(p) for p in selected], "project_build_included": include_project,
        "project_source_sha256": source_fingerprint,
        "file_count": sum(sum(stat.S_ISREG(v[2]) for v in x.values()) for x in snapshots.values()),
        "producer_idle_acknowledged": producer_idle,
        "acceptance": "UNQUALIFIED cache progress, not compiled input lineage or proof acceptance; current Lake recipes, fresh owned checks and independent audits remain required",
    }
    if not apply:
        return report
    if not producer_idle:
        raise ValueError("Coordinate an idle producer first, then supply --producer-idle")
    state.mkdir(exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="provision-stage-", dir=state))
    published = False
    try:
        files = 0
        for relative in selected:
            target = stage / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            files += clone_tree(source / ".lake" / relative, target, snapshots[str(relative)])
        for relative in selected:
            if inventory(source / ".lake" / relative) != snapshots[str(relative)]:
                raise ValueError(f"Producer tree changed: {relative}")
        if source_identity != ci.identity(source) or target_identity != ci.identity(repo):
            raise ValueError("Compiler/configuration changed during provisioning")
        if packages(source) != locked:
            raise ValueError("Locked package state changed during provisioning")
        if include_project and (project_sources(source) != source_fingerprint
                                or project_sources(repo) != source_fingerprint):
            raise ValueError("Project sources changed during provisioning")
        report.update(status="seeded", cloned_files=files, completed_unix=time.time())
        report["qualification"] = "UNQUALIFIED-DIAGNOSTIC-SEED"
        report["receipt"] = str(destination / "provision-receipt.json")
        # Publish qualification with the bundle, so a receipt-write failure cannot
        # leave an installed cache falsely reported as refused or undocumented.
        ci.write_json(stage / "provision-receipt.json", report)
        # Stage privately, then publish the complete bundle while both workspaces
        # are coordinated idle. A competing destination is never merged/overwritten.
        if destination.exists() or destination.is_symlink():
            raise ValueError("Destination appeared during provisioning")
        publish(stage, destination)
        published = True
        return report
    finally:
        if not published:
            shutil.rmtree(stage)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path, help="Fresh Git checkout without .lake")
    parser.add_argument("--source", required=True, type=Path, help="Compatible completed producer")
    parser.add_argument("--include-project", action="store_true", help="Requires matching full project Lean sources")
    parser.add_argument("--apply", action="store_true", help="Default only plans and validates")
    parser.add_argument("--producer-idle", action="store_true", help="Both workspace owners confirmed no builds/writes")
    args = parser.parse_args(argv)
    try:
        result = seed(args.source, args.repo, args.include_project, args.apply, args.producer_idle)
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"Provisioning refused: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
