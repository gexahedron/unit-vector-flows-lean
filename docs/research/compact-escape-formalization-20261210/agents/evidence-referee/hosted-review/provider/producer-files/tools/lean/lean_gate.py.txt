#!/usr/bin/env python3
"""Memory-aware process admission for Lake; never changes Lean's proof options."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import time


def main():
    compiler = os.environ["JAIN_REAL_LEAN"]
    arguments = sys.argv[1:]
    # Dependency discovery and version probes do not elaborate proofs.
    probes = {"--version", "--short-version", "--githash", "--print-prefix",
              "--print-libdir", "--help", "--deps", "--src-deps", "-v", "-V", "-g", "-h"}
    if any(arg in probes for arg in arguments):
        return subprocess.call([compiler, *arguments])
    directory = Path(os.environ["JAIN_LEAN_SLOTS"])
    directory.mkdir(parents=True, exist_ok=True)
    jobs = int(os.environ["JAIN_LEAN_JOBS"])
    memory = int(os.environ["JAIN_LEAN_MEMORY_MIB"])
    if jobs <= 0 or memory <= 0:
        raise ValueError("Invalid resource limits")
    while True:
        for i in range(jobs):
            slot = (directory / str(i)).open("a")
            try:
                fcntl.flock(slot, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                slot.close()
                continue
            try:
                return subprocess.call([compiler, *arguments, "-j1", f"-M{memory}"])
            finally:
                slot.close()
        time.sleep(0.1)


if __name__ == "__main__":
    sys.exit(main())
