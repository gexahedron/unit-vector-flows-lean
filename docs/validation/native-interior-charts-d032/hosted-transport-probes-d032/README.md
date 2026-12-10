# Exact transport probes for the D032 hosted receiver

This packet preserves the **exact executed probe source** and its final
**13-probe report**. The report binds receiver SHA-256
`852867f4a111b3dbe98e23057b8f4b6217ea89c57584a2f098f113e3862ede7f`
(Git blob `2f8edb2bee3cf62597e661794ab4be7cc503104f`).

These are synthetic source/transport checks. They use mocked provider POST
responses and temporary files; they make **zero network requests** and invoke
**no Lean compiler**. They do not authenticate a real hosted proof packet,
certify any mathematical theorem, or replace independent review of the actual
nineteen compiler receipts and complete audit.

## Preserved bytes

| File | Bytes | SHA-256 |
|---|---:|---|
| `transport_negative_probes_d032.py` | 6,612 | `04fb9ae6a0f9757a1576b0bbc03102d0f533e5da939c5e9daeb52f1a18ed048e` |
| `transport-negative-probes.json` | 1,470 | `7a3a737d1818728beddda7fa5b69b58ee788d32493bb96907e9970578a6187a8` |

The probes cover duplicate and non-finite JSON, an incorrect hosted context,
symlinks, bounded command output, multipart ordering and empty files, exact
blob-only POST structure, returned blob identity, bytes changed before the
first POST, unsafe or nonregular ZIP members, and actual PR integration
parentage. The report lists each result separately.

The probe source is retained without edits. Its sibling-file import expects a
copy of the pinned receiver next to it, so replay uses a temporary staging
directory instead of modifying this archived source.

## Replay from the repository root

```python
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

repo = Path.cwd()
packet = repo / "docs/validation/native-interior-charts-d032/hosted-transport-probes-d032"
receiver = repo / "tools/lean/native_interior_hosted_receive_d032.py"
assert hashlib.sha256(receiver.read_bytes()).hexdigest() == \
    "852867f4a111b3dbe98e23057b8f4b6217ea89c57584a2f098f113e3862ede7f"
with tempfile.TemporaryDirectory(prefix="d032-transport-replay-") as temporary:
    work = Path(temporary)
    shutil.copyfile(receiver, work / receiver.name)
    probe = packet / "transport_negative_probes_d032.py"
    shutil.copyfile(probe, work / probe.name)
    subprocess.run([sys.executable, str(work / probe.name)], cwd=repo, check=True)
    assert (work / "transport-negative-probes.json").read_bytes() == \
        (packet / "transport-negative-probes.json").read_bytes()
```

This replay is a transport-source check only. Pending or failed producer runs
remain separate from successful evidence verification, and the receiver's
successful result still requires original-contract and mathematical review.
