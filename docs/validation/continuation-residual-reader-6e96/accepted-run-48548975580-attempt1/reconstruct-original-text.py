"""Reassemble the exact mirrored original text records; no compiler execution."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
base = Path(__file__).resolve().parent
manifest = json.loads((base / "originals.manifest.json").read_text())
prefix = "docs/validation/continuation-residual-reader-6e96/accepted-run-48548975580-attempt1/"
args.out.mkdir(parents=True, exist_ok=False)
for record in manifest["records"]:
    relative = Path(record["original"])
    assert not relative.is_absolute() and ".." not in relative.parts
    pieces = []
    for part in record["parts"]:
        assert part["path"].startswith(prefix)
        source = base / part["path"][len(prefix):]
        contents = source.read_bytes()
        assert len(contents) == part["bytes"]
        assert hashlib.sha256(contents).hexdigest() == part["sha256"]
        pieces.append(contents)
    contents = b"".join(pieces)
    assert len(contents) == record["bytes"]
    assert hashlib.sha256(contents).hexdigest() == record["sha256"]
    target = args.out / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        stream.write(contents)
print(json.dumps({"status": "mirrored-original-text-reconstructed",
                  "records": len(manifest["records"]),
                  "external_original": manifest["external_original"]}, indent=2))
