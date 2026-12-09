# Actual native interior-stratum compiler evidence

The original provider artifact is preserved byte-for-byte in the two ordered
`original-artifact.zip.part-*` files. Its reconstruction manifest records the
complete and individual sizes, SHA256 hashes, offsets and Git blob identifiers.
The whole ZIP is 11,379,747 bytes, SHA256
`5682c8cc91fc38fb4d98608f803addcac1b4462bfecb44eac92a42d166584040`.

## Exact producer

- Proof run: [48373133683, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48373133683/attempts/1).
- Original artifact: `16327771620`.
- Contribution head: `e0c40ba3bd9495f53750c074550e77c5d20307a0`.
- Actually checked integration: `a00ab7760efa6ae715e366a0757c2ba2f44e5018`.
- Actual first parent/base: `53cb74c56ca869acc0db338fcf8856d998e4b278`.
- Receiver: [48386369414, attempt 2](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48386369414/attempts/2), fixed source `951b8b282af885eef7bdf82bb34a468e23ed4c75`.

All nineteen owned roots passed fresh checks with warnings as errors. The
complete 114 owned compiler companions are inside the original ZIP's tar
payload. Its 168 payload files and original manifest remain unchanged.
The raw compiler input/receipt records and audit output are also available in
`readable/`; deterministic gzip files preserve four larger original members.
Each compressed representation records a checked full-byte round trip.

The receiver created 24 Git blobs for 23 logical payload files. It did not
change a tree, branch, PR or status. `receipt.json` and
`publication-progress.json` retain its exact responses. The containing later
Git commit supplies durable references to those bytes.
`transport-review.json` independently binds every physical part and confirms
that the original artifact and all fourteen readable files agree with the
separate local download and verification. `local-verification/` retains that
checker's exact report and provider captures; the four differing metadata
hashes are explicitly recorded. The compiler, audit, source and original
contract fields of both verification reports are identical.

## Reconstruct the exact original ZIP

Run from this directory. The output is created exclusively and an existing file
will not be overwritten:

```python
import hashlib
import json
from pathlib import Path

root = Path('.')
manifest = json.loads((root / 'original-artifact.zip.parts.json').read_text())
data = b''.join((root / part['file']).read_bytes()
                for part in manifest['ordered_parts'])
assert len(data) == manifest['bytes']
assert hashlib.sha256(data).hexdigest() == manifest['sha256']
with (root / manifest['original_file']).open('xb') as output:
    output.write(data)
```

## Acceptance scope

This archive is authenticated compiler and declaration evidence. Independent
mathematical review must inspect the actual 48 public types, 18 expanded
contract bodies and all originating declarations against the unchanged
statement and assumptions. Its successful machine checks do not by themselves
change the blueprint action. The full selected-family premise, the separately
owned selection construction and all seven original dependency arrows remain.
No complete operational provider-job log is included.
