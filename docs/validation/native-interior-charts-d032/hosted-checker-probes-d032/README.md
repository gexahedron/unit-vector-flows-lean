# Hosted evidence checker: bounded source and parser probes

This directory records source verification of the independent d032 hosted
evidence checker. It contains **no successful compiler evidence and no
mathematical acceptance**. The corrected producer run remains subject to a
separate review of its actual nineteen fresh receipts, full public types,
eighteen complete contract bodies, and exhaustive originating declarations.

The tested checker is `tools/lean/native_interior_hosted_review_d032.py`,
49,351 bytes, SHA256
`854926a14f6b19f3de366e3bb27b51a4b60ab620ba6636eb9c6505d0d4579ca9`.
The exact executed probe source is preserved as `probe_checker_d032.py`.
`checker-probes-d032.json` is the exact resulting report, SHA256
`8ec17650bfac7a0094af094c3d50f9ec99dad01a07296d3f70c55f62073b6359`.

## What was checked

All 28 mathematical source and common-control pins were rehashed against the
fixed proof commit `e0c40ba3bd9495f53750c074550e77c5d20307a0`. Python syntax
checking passed. The bounded fixtures then exercised 21 cases: two complete
synthetic receipt/audit cases and nineteen malformed cases which must reject.
The report lists each result and rejection reason.

The first positive fixture supplies nineteen synthetic fresh receipts with
their ordered owned imports, six output companions, inherited import bindings,
stable-input flags, and exact warning-as-error commands. Its incremental log
does not contain the parent Lake invocation. The pinned common `run_logged`
prints that parent command to provider stdout, outside this child-output log;
the checker binds the command through the reviewed common source/workflow and
the original successful summary. It preserves the complete child log. The
nested fresh compiler invocations do occur in `fresh-driver.log` and remain
checked there.

The second positive fixture supplies the pinned 48 public heads, all eighteen
contract bodies including three theorem-valued instance proofs, and one
additional private declaration per origin. These are deliberately **synthetic
types, bodies and declarations**. Their purpose is to exercise the parser and
independent counts, not to provide mathematical evidence. Negative cases cover
cached owned-root substitution, missing fresh roots, unstable inputs, weakened
warning-as-error flags, changed output or import hashes, escaped project
imports, nonstandard private axioms, missing or truncated bodies, incorrect
instance kinds, duplicate origins, wrong counts, duplicate JSON keys,
non-finite JSON numbers and archive path traversal.

## Replay

Run the following from the repository root with Python 3.11 or newer. The
fixed proof commit, original baseline
`b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd`, and the already published first
failed-run manifest must be locally readable. This recipe copies the exact
checker and probe into a temporary directory, substitutes only the local
repository path in that temporary probe copy, and verifies the resulting
report byte-for-byte. It invokes no Lean compiler and changes no Git ref or
tracked file.

```bash
python3 - <<'PY'
from pathlib import Path
import hashlib
import subprocess
import sys
import tempfile

repo = Path.cwd().resolve()
saved = repo / 'docs/validation/native-interior-charts-d032/hosted-checker-probes-d032'
checker = (repo / 'tools/lean/native_interior_hosted_review_d032.py').read_bytes()
assert hashlib.sha256(checker).hexdigest() == '854926a14f6b19f3de366e3bb27b51a4b60ab620ba6636eb9c6505d0d4579ca9'
source = (saved / 'probe_checker_d032.py').read_text()
old = "repo = Path('/home/agent/jain-d032/repo')"
assert source.count(old) == 1
with tempfile.TemporaryDirectory(prefix='d032-checker-probe-') as name:
    temporary = Path(name)
    (temporary / 'native_interior_hosted_review_d032.py').write_bytes(checker)
    (temporary / 'probe_checker_d032.py').write_text(source.replace(old, 'repo = Path(' + repr(str(repo)) + ')'))
    subprocess.run([sys.executable, str(temporary / 'probe_checker_d032.py')], check=True)
    assert (temporary / 'checker-probes-d032.json').read_bytes() == (saved / 'checker-probes-d032.json').read_bytes()
PY
```

## Separate actual failed-packet observation

`old-failed-packet-parser-result.json` records a distinct check using the
previously authenticated ZIP from failed run `48353446060`, attempt 1, SHA256
`76a6795b13b5dd63e78211e1895acc5e2b6b66cd408fd7ac02daec983420ed2d`.
That real ZIP passed checksum, safe ZIP/tar parsing, exact manifest equality,
and padding checks. It was then correctly rejected at the complete-member
inventory guard because the earlier audit-kind failure produced no fresh
receipts or fresh owned outputs. The original failed packet and its earlier
independent review remain under `scoped-failure-48353446060-1/`.

This observation is not counted among the 21 synthetic cases. It neither
represents a successful proof run nor substitutes for inspection of the
corrected producer's eventual actual output.
