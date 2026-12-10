#!/usr/bin/env python3
"""Run ci.py with one artifact cache shared by local Git worktrees.

All ci.py arguments are supported. Cache precedence is --cache-dir, then a
nonempty JAIN_LEAN_CACHE, then <git-common-dir>/jain-lean-cache. Outside Git,
the fallback is <repo>/.lean-ci/cache. Plans, runs, and strict checks keep ci.py's
workspace-local state. The underlying build/checkpoint implementation is unchanged.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
from typing import Mapping


def select_cache(
    repo: Path,
    explicit: Path | None = None,
    environment: Mapping[str, str] | None = None,
) -> Path:
    """Select a path without creating cache directories or changing Git state."""
    if explicit is not None:
        return explicit.expanduser().resolve()
    environment = os.environ if environment is None else environment
    configured = environment.get("JAIN_LEAN_CACHE")
    if configured:
        return Path(configured).expanduser().resolve()
    repo = repo.expanduser().resolve()
    try:
        result = subprocess.run(
            ["git", "--no-optional-locks", "-c", "core.fsmonitor=false", "-C", str(repo),
             "rev-parse", "--path-format=absolute", "--git-common-dir"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
        )
    except FileNotFoundError:
        result = None
    if result is not None and result.returncode == 0 and result.stdout.strip():
        return Path(result.stdout.strip()).resolve() / "jain-lean-cache"
    return repo / ".lean-ci" / "cache"


def main(argv: list[str] | None = None) -> None:
    # Parse only options needed to choose the cache. ci.py owns its complete
    # argument parser, help, state handling, proof checks, and exit status.
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--cache-dir", type=Path)
    args, forwarded = parser.parse_known_args(argv)
    repo = args.repo.expanduser().resolve()
    cache = select_cache(repo, args.cache_dir)
    print(f"Lean artifact cache: {cache}", file=sys.stderr, flush=True)
    # Keep the driver's PID and signal handling: cancellation must reach ci.py's
    # cleanup handlers rather than leave its compiler processes orphaned.
    os.execv(sys.executable, [
        sys.executable, str(Path(__file__).with_name("ci.py")),
        "--repo", str(repo), "--cache-dir", str(cache), *forwarded,
    ])


if __name__ == "__main__":
    main()
