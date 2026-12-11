#!/usr/bin/env python3
"""Reconstruct the exact authenticated provider ZIP from these committed parts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, required=True)
args = parser.parse_args()
root = Path(__file__).resolve().parent
index = json.loads((root / "archive-index.json").read_text())
if args.output.exists():
    raise SystemExit("Output already exists; choose a fresh path")
args.output.parent.mkdir(parents=True, exist_ok=True)
fd, name = tempfile.mkstemp(prefix=".disc-preglue-archive-", dir=args.output.parent)
try:
    digest = hashlib.sha256()
    count = 0
    with os.fdopen(fd, "wb") as output:
        for part in index["parts"]:
            path = Path(part["path"])
            if len(path.parts) != 1 or path.name in ("", ".", ".."):
                raise ValueError("Invalid part name")
            raw = (root / path).read_bytes()
            if len(raw) != part["bytes"] or hashlib.sha256(raw).hexdigest() != part["sha256"]:
                raise ValueError("Part integrity failure: " + path.name)
            output.write(raw)
            digest.update(raw)
            count += len(raw)
    if count != index["artifact_bytes"] or digest.hexdigest() != index["artifact_sha256"]:
        raise ValueError("Complete archive integrity failure")
    # Refuse to overwrite a file created after the initial existence check.
    os.link(name, args.output)
    print(f"Reconstructed {count} bytes; SHA256 {digest.hexdigest()}")
finally:
    Path(name).unlink(missing_ok=True)
