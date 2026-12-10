# Compact path arcs: standard local fresh-gate evidence

Accepted source: `da17d1ab922da4ea7aeef3fd003013a43df8fc7b`.
Standard local run: `1796901497855466864`.
This directory records the successful unchanged `local_ci.py --fresh` execution
and the separate independent evidence review.

## Complete at this checkpoint

The **1,801,740-byte standard run archive** is durably stored in the fourteen
binary files named by [standard-archive-parts.json](standard-archive-parts.json).
Its SHA256 is
`735a972f3a054742e1fa261bdcb6c71b3945b3e683c36eae36719df10403b483`.
It contains the complete run, all 24 freshly compiled owned output files,
actual invocation and cache-admission receipts, the full imported-artifact
provenance report, and the exact sources/configuration/controllers.
[standard-archive-manifest.json](standard-archive-manifest.json) lists all
56 regular archive members and their exact hashes.

[verification.json](verification.json) records the independent check of every
strict result and recorded import, including all 70 explicitly bound native
Lake hash/trace companions. The exhaustive audit matches all 21 actual-origin
declarations, 16 complete required public types and both definition bodies.
The root's separate mathematical decision is in
[final-acceptance.md](../final-acceptance.md); source/manuscript reviews in the
parent directory remain part of the review record.

## Larger reviewed packet: transport pending

The larger **10,722,522-byte complete review packet**, SHA256
`7fe830e6838363a90a201367594afbfc1e02a48a1cae7608e5ecfcda6fca9650`,
was fully verified locally. Its [archive receipt](archive-receipt.json) and
[packet manifest](packet-manifest.json) are published here, but **its binary
transport is not complete at this checkpoint**. It additionally retains the
provider-authenticated donor metadata ZIP and the individual 70 native
metadata files. A later evidence-only commit will add its binary parts.
See [transport-status.json](transport-status.json) for the explicit distinction.

The imported-package provenance already binds the standard run to authenticated
donor records: 1,462 native mappings and 10,234 output artifacts. Original donor
run `48169698680` and transport metadata artifact `16360431262` are named in
the retained receipts. These provide cache provenance; the new owned roots
were freshly compiled by the unchanged standard gate.

## Reassemble the complete standard archive

From this directory, the following verifies every part before writing the exact
archive. It refuses to overwrite an existing destination.

```python
import hashlib, json
from pathlib import Path

manifest = json.loads(Path("standard-archive-parts.json").read_text())
digest = hashlib.sha256()
with Path(manifest["archive_name"]).open("xb") as output:
    for part in manifest["parts"]:
        data = Path(part["path"]).read_bytes()
        assert len(data) == part["bytes"]
        assert hashlib.sha256(data).hexdigest() == part["sha256"]
        blob = b"blob " + str(len(data)).encode() + b"\0" + data
        assert hashlib.sha1(blob).hexdigest() == part["git_blob"]
        digest.update(data)
        output.write(data)
assert digest.hexdigest() == manifest["sha256"]
```

The archive is standard gzip-compressed tar. The verifier source preserved here
is the exact independent checker used in the original private execution
environment. The receipts distinguish successful standard compilation from
separate mathematical acceptance. They make no claim that a hosted CI run
succeeded or that the entire Jain conjecture formalization is complete.
