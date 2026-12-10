# Original successful integration log: lossless byte parts

Producer `e781f88e356706c1aa09a6e30b2601e0ef811de2`, tree `b7c1c42932ac4e74bf2cb0451f228f891ff875f5`; run **48425272066**, attempt **1**, job **148737072694**, event **push**, workflow **446940646** (`.github/workflows/continuation-equation-phase-integration-check-0b33.yml`).

The original job completed successfully at **2026-12-09 23:28:18 UTC**. Its pack reports `strict-roots-passed-review-required`, complete fresh receipts, and a corroborated audit covering **34 owners / 265 required public heads**. Exact original artifact metadata and the logged audit total are in `success-summary.json`. Archive-content verification and action acceptance remain separate.

## Exact log reconstruction

The complete original log is stored as **38 raw binary Git blobs** in `job.log.parts/0000.bin` through `0037.bin`. Parts 0–36 each contain 65,536 bytes; part 37 contains 14,260 bytes. Concatenation preserves **all 2,439,092 original bytes**, including the leading UTF8 BOM `efbbbf`. No text decoding, trimming, separators, or newline conversion is permitted.

- Full SHA256: `444eec402bba39f5ecde89a07081df640a20f3cc5dcd2eab24f469ba433888f3`
- Expected Git blob SHA1 of the reconstructed full log: `019dd731b0e3326649c0ae3a2b2bf2e333e7258f`
- Each part's exact index, offset, size, SHA256 and confirmed Git blob are in `job.log.parts-manifest.json`.

Run the following **from this packet directory** to verify every byte and produce `job.log`:

```python
import hashlib, json
from pathlib import Path
m = json.loads(Path("job.log.parts-manifest.json").read_text())
assert m["complete"] and len(m["parts"]) == m["expected_part_count"] == 38
data = bytearray()
for index, part in enumerate(m["parts"]):
    assert part["index"] == index and part["byte_offset"] == len(data)
    raw = Path(part["path"]).read_bytes()
    assert len(raw) == part["bytes"]
    assert hashlib.sha256(raw).hexdigest() == part["sha256"]
    data.extend(raw)
assert bytes(data[:3]).hex() == m["bom_hex"]
assert len(data) == m["full_bytes"]
assert hashlib.sha256(data).hexdigest() == m["full_sha256"]
header = b"blob " + str(len(data)).encode("ascii") + b"\0"
assert hashlib.sha1(header + data).hexdigest() == m["expected_full_git_blob"]
Path("job.log").write_bytes(data)
```

The original ZIP remains artifact **16346667288**: **20,889,345 bytes**, SHA256 `20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f`. The inner tar is **20,818,715 bytes**, SHA256 `26a516e841070e41f35a65ea83431af4356d2722f8b09020a5fc73124505dffc`. Neither archive is copied into this packet. Chunking changes storage only; the reconstructed original log is exact.

## Connector transport for the two UTF8 boundary parts

The original raw Git blobs are correct and unchanged. Parts **27 and 28** split a UTF8 character at the fixed byte boundary; they are the only two of the 38 original parts rejected by the reviewed helper's strict UTF8 decoder.

The file connector can text-decode/re-encode these raw binary files even when asked for `encoding=base64`. For example, its returned payload for part 27 replaced the final bytes `e2 84` with the UTF8 replacement character. Such a transformed retrieval payload must not be confused with the stored Git blob.

For connector-based reads, use the additional ASCII text mirrors:

- `job.log.parts-base64/0027.b64`
- `job.log.parts-base64/0028.b64`

Retrieve each mirror **as UTF8 text**, verify its exact text byte count and SHA256 against that part's `transport_mirror` metadata, then base64-decode **exactly once**. Verify the decoded byte count and SHA256 against the original part metadata before concatenating it with the other raw parts. The mirror text is canonical ASCII base64 with no extra newline.

Ordinary Git binary reads and the reconstruction code above continue to use the unchanged `.bin` files. The mirrors address connector transport only; they do not change the original log or add any proof/archive acceptance claim.
