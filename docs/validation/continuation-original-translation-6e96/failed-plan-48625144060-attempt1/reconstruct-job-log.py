#!/usr/bin/env python3
"""Verify exact original job-log bytes; write only when --output is explicit."""
import argparse, hashlib, json
from pathlib import Path
p = argparse.ArgumentParser()
p.add_argument("--output", type=Path)
args = p.parse_args()
base = Path(__file__).resolve().parent
manifest = json.loads((base / "job-log-manifest.json").read_bytes())
pieces = []
seen = set()
for item in manifest["parts"]:
    rel = Path(item["path"])
    assert not rel.is_absolute() and ".." not in rel.parts and str(rel) == item["path"]
    assert rel.parts[0] == "job-log" and item["path"] not in seen
    seen.add(item["path"])
    data = (base / rel).read_bytes()
    data.decode("utf-8")
    assert len(data) == item["bytes"]
    assert hashlib.sha256(data).hexdigest() == item["sha256"]
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == item["git_blob"]
    pieces.append(data)
data = b"".join(pieces)
original = manifest["original"]
assert len(data) == original["bytes"]
assert hashlib.sha256(data).hexdigest() == original["sha256"]
assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == original["git_blob"]
if args.output:
    if args.output.exists():
        assert args.output.read_bytes() == data
    else:
        args.output.write_bytes(data)
print(json.dumps({"status": "PASS", "bytes": len(data), "sha256": original["sha256"], "parts": len(pieces), "output_written": bool(args.output)}))
