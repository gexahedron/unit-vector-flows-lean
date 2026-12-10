#!/usr/bin/env python3
"""Verify/reconstruct the exact original hosted log. No compiler or cache action."""
from pathlib import Path
import argparse, hashlib, json

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "manifest.json").read_bytes())
    for record in manifest["raw_terminal_records"]:
        path = Path(record["path"])
        assert not path.is_absolute() and ".." not in path.parts
        data = (here / path).read_bytes()
        assert len(data) == record["bytes"]
        assert hashlib.sha256(data).hexdigest() == record["sha256"]
        json.loads(data)
    chunks = []
    for part in manifest["parts"]:
        path = Path(part["path"])
        assert not path.is_absolute() and ".." not in path.parts
        data = (here / path).read_bytes()
        assert len(data) == part["bytes"] <= manifest["maximum_part_bytes"]
        assert hashlib.sha256(data).hexdigest() == part["sha256"]
        chunks.append(data)
    raw = b"".join(chunks)
    assert len(raw) == manifest["original_bytes"]
    assert hashlib.sha256(raw).hexdigest() == manifest["original_sha256"]
    raw.decode("utf-8")
    if args.output is not None:
        with args.output.open("xb") as target:
            target.write(raw)
    print(json.dumps({"status": "PASS-lossless-original-log-reconstruction",
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "qualification": "Failed-run diagnostic bytes only; no compiler acceptance."}, sort_keys=True))

if __name__ == "__main__":
    main()
