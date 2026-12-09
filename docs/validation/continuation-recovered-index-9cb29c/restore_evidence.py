#!/usr/bin/env python3
"""Reassemble the exact evidence archive from the adjacent binary parts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    publication = json.loads((here / "publication.json").read_text())
    output = args.output.resolve()
    if output.exists():
        raise FileExistsError(f"Output already exists: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    total = 0
    descriptor, temporary = tempfile.mkstemp(prefix=".continuation-index-", dir=output.parent)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            for part in publication["parts"]:
                path = (here / part["path"]).resolve()
                if not path.is_relative_to(here):
                    raise ValueError("Part path leaves the evidence directory")
                data = path.read_bytes()
                if len(data) != part["bytes"] or hashlib.sha256(data).hexdigest() != part["sha256"]:
                    raise ValueError(f"Part integrity failure: {part['path']}")
                stream.write(data)
                digest.update(data)
                total += len(data)
        artifact = publication["artifact"]
        if total != artifact["bytes"] or digest.hexdigest() != artifact["sha256"]:
            raise ValueError("Reassembled archive differs from the accepted packet")
        # Refuse replacing an output that appeared during verification.
        os.link(temporary, output)
    finally:
        Path(temporary).unlink(missing_ok=True)
    print(json.dumps({"archive": str(output), "bytes": total,
                      "sha256": digest.hexdigest(), "status": "exact archive restored"}, indent=2))


if __name__ == "__main__":
    main()
