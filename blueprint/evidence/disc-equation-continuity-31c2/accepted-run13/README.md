# Accepted run13: exact original artifact, published in parts

This directory is a lossless publication of the original GitHub Actions artifact for PR #124. The compiler output is preserved as the original ZIP bytes split into small files. Reassembly produces the same ZIP accepted by the unchanged independent validator; it does not regenerate the ZIP or its inner archive.

## Accepted source and execution

| Item | Identity |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Source head | `0fd6fcdf8cf404ab1b45fd589e537448ea84df43` |
| Tested integration | `8120a2aab65eb74d79555573b972817d1ce5447e` |
| Actual checked base | `91b15b1071cda809af2291ec25274899fa6ec472` |
| Event base | `c920366c05d0904ac995f808b89d850b30dac08b` |
| Workflow run / attempt | `48199369452` / `1` |
| Job | `147947418736` |
| Original artifact | `16236870084` |
| Original ZIP bytes | `7692358` |
| Original ZIP SHA256 | `b92002efd363b2b4f49f6f948eb676e44437685cc1d86307e5ad650eb0eaf850` |
| Original ZIP Git blob SHA1 | `3f04931d5aa865904fff0f3b975046ca1c2aac2a` |

The authoritative acceptance report is copied without modification at `review/independent-acceptance-run13.json`. It records ten fresh compiler records, 60 owned output files and 32,851 inherited files. The fresh origin audit records 322 declarations, including 158 private declarations, 44 required public heads and nine implementation origins. The recursive axiom union is exactly `Quot.sound`, `Classical.choice` and `propext`. These are this run's own fresh results.

The mathematical action, hypotheses and source reviews are preserved under `review/`. These are historical byte snapshots, including `review/contract.md` and `review/proof-map.md`: they preserve the versions reviewed when this packet was assembled and may describe an earlier pending publication state. The current `contract.md`, `proof-map.md` and `acceptance.json` in the parent evidence directory carry the current repository status; their bytes need not match these snapshots. Acceptance is bound to the exact source and tested integration above. A later merge or publication is a separate operation; this packet does not claim that a later repository state was freshly compiled.

## Publication layout

| Path | Preserved content |
| --- | --- |
| `original-artifact.parts/` | Fifteen ordered binary slices and their manifest: fourteen parts of 524288 bytes and a final part of 352326 bytes. |
| `reassemble_original_artifact.py` | Small reconstruction script with pinned full ZIP identity, strict part checks and no-overwrite output publication. |
| `official-provenance.tar.gz` | Deterministic lossless archive of all fourteen raw official API/log/Git provenance files, plus the byte inventory. |
| `official-provenance.manifest.json` | Exact original byte sizes, SHA256 values and Git blob SHA1 values for the archived raw files; identical bytes are also inside the archive. |
| `artifact-manifest.json` | Exact `manifest.json` member from the original ZIP. It inventories all 94 inner evidence files. |
| `receipts/` | Exact plan, summary and ten-record strict-results JSON from the canonical evidence archive. |
| `logs/` | Exact fresh compiler logs, fresh Audit log, fresh-driver log and incremental log. Empty compiler logs are retained. |
| `review/` | Byte-preserved acceptance, contract, source, gate and prerequisite review snapshots, including the unchanged independent validator. |
| `publication-manifest.json` | File inventory and original/member identities for this transport publication. |

No standalone copy of the 13.8 MB inherited-input JSON, inner archive or 60 native output bodies is published alongside the parts. Their complete original bytes remain inside the reconstructed ZIP. All published files are at most 524288 bytes.

The publication manifest inventories every file in this directory except itself, avoiding a recursive self-hash. Its separately listed latest-main compatibility reviews are immutable external references to the parent evidence directory; they are not additional compiler results or members of this packet.

## Reconstruct the original ZIP

From the repository root, choose a new temporary directory and run:

```bash
jain_run13_bundle="blueprint/evidence/disc-equation-continuity-31c2/accepted-run13"
jain_run13_replay="$(mktemp -d)"
python3 "$jain_run13_bundle/reassemble_original_artifact.py" \
  --output "$jain_run13_replay/artifact.zip"
```

The script checks the exact ordered part names, each part's size/SHA256/Git blob SHA1, and the reconstructed original's full size/SHA256/Git blob SHA1. It refuses duplicate JSON keys, missing or unexpected parts, symlinked parts, and an existing output file. A partial or invalid reconstruction is never published as the output.

The successful output must identify the original 7692358-byte ZIP with SHA256 `b92002efd363b2b4f49f6f948eb676e44437685cc1d86307e5ad650eb0eaf850`. The unchanged validator is then applied to this reconstructed file.

## Extract the preserved official provenance

```bash
mkdir "$jain_run13_replay/provenance"
tar -xzf "$jain_run13_bundle/official-provenance.tar.gz" \
  -C "$jain_run13_replay/provenance"
```

The archive contains the exact accepted `run-api.json`, `jobs-api.json`, `pr-api.json`, `artifacts-api.json`, `integration-api.json` and `job.log`, plus the initial jobs snapshot, source/base commit APIs, ancestry comparison, complete trees API and three raw `.git-commit` objects. The inner and outer `official-provenance.manifest.json` files must be byte-identical. Its inventory authenticates every extracted file. The six metadata/log hashes used by the authoritative acceptance report match these preserved bytes exactly.

For example, verify the extracted inventory without modifying its files:

```bash
python3 - "$jain_run13_replay/provenance" <<'PY'
import hashlib, json, sys
from pathlib import Path
directory = Path(sys.argv[1])
manifest = json.loads((directory / "official-provenance.manifest.json").read_text())
for name, receipt in manifest["files"].items():
    data = (directory / name).read_bytes()
    if len(data) != receipt["bytes"]:
        raise ValueError("Size mismatch: " + name)
    if hashlib.sha256(data).hexdigest() != receipt["sha256"]:
        raise ValueError("SHA256 mismatch: " + name)
    git_blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if git_blob != receipt["git_blob_sha1"]:
        raise ValueError("Git blob mismatch: " + name)
print("Verified all preserved raw provenance files.")
PY
```

## Replay the unchanged independent validator

Use a verified Git checkout containing the accepted source, tested integration, checked base, event-base ancestry and original-action history. The raw commit/tree data is preserved for independent object verification. The existing checker documentation at `review/checkers/README.md` describes its Git and source requirements.

```bash
python3 "$jain_run13_bundle/review/checkers/validate_evidence.py" \
  --repo /path/to/verified-Git-checkout \
  --head 0fd6fcdf8cf404ab1b45fd589e537448ea84df43 \
  --run-api "$jain_run13_replay/provenance/run-api.json" \
  --jobs-api "$jain_run13_replay/provenance/jobs-api.json" \
  --pr-api "$jain_run13_replay/provenance/pr-api.json" \
  --integration-api "$jain_run13_replay/provenance/integration-api.json" \
  --artifact-api "$jain_run13_replay/provenance/artifacts-api.json" \
  --job-log "$jain_run13_replay/provenance/job.log" \
  --artifact-zip "$jain_run13_replay/artifact.zip" \
  --report "$jain_run13_replay/independent-replay.json"
```

The validator's unchanged SHA256 is `11eb7a3ff69358952d86595ac035ae3ac80cf70608b6136f82cf712567be915a`. Its rules still require the original source/run binding, private output companions, stable inputs, all ten fresh roots, the complete nine-origin audit, all 44 required public heads, and the original action. The separately preserved `review/independent-reconstruction-acceptance-run13.json` records an actual successful replay against a byte-identical reconstruction and the extracted permanent provenance copies.

## Locate the full inherited map and native outputs

The original ZIP has exactly these three members:

- `evidence.tar.gz` — 7671580 bytes, SHA256 `f0795037c35b009969fc093069f31aa6a69fab16e31412b17a710d3d3de1049f`.
- `evidence.sha256` — the original inner archive checksum file.
- `manifest.json` — copied exactly as `artifact-manifest.json` in this publication.

Inside `evidence.tar.gz`, the full inherited mapping is at `run/strict-inherited.json`: 13807703 bytes, SHA256 `ec27b997ca1c2a54fc69f7662787e8dd65c7d3ddde87945eb7d5943610dadd00`. It contains all 32,851 mappings from fresh-namespace dependency paths to their original source artifact paths and digests, together with the stable-input result and ten owned roots.

The native owned outputs are the 60 `run/strict/` members enumerated in the exact artifact manifest. Their private/server/IR companions are retained. Their individual paths, sizes and digests, plus the inherited-map identity, are also referenced in `publication-manifest.json`.

To inspect these files locally after reconstruction, extract the original ZIP and then the original inner archive into a fresh directory:

```bash
mkdir "$jain_run13_replay/original-zip" "$jain_run13_replay/inner-evidence"
python3 -m zipfile -e "$jain_run13_replay/artifact.zip" \
  "$jain_run13_replay/original-zip"
tar -xzf "$jain_run13_replay/original-zip/evidence.tar.gz" \
  -C "$jain_run13_replay/inner-evidence"
```

This extraction is for local inspection or independent replay. It does not create additional published copies of the large embedded files.

