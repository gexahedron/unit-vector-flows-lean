# Independent workflow review: owned failed-progress donor refresh

Status: source-only PASS for the exact validation workflow candidate. No workflow, compiler, restoration, archive download, or branch mutation was performed during this review. This is cache-transport review, not proof acceptance.

## Exact inputs

- Baseline workflow Git blob: 182a95fab2ff2c5e3887a8557bc6140abc154b42.
- Prior independent baseline review: d1e68bb78be7244b689718cb71d1c3410e39c724.
- Baseline bytes: 9672; SHA-256: 867ded2b9f615be3a3c188c263d1caf81ad34946ecd155aec310fd512922f760.
- Candidate workflow Git blob: e85e3fe7eceae7b5ba2bb0d2465fb1986126de0b.
- Candidate bytes: 9679; independently recomputed SHA-256: d1d6c5e977d16360a13c71a1814b039b220bf0d88dd3c0204ea7374465dc75b8.

Both blobs were fetched independently. An executable exact-string comparison verified that applying precisely the six replacement rules below (eight line occurrences in total) reconstructs the complete candidate byte for byte. Both files have 208 split lines.

## Complete delta

1. Three occurrences of the owned cache-key prefix change from continuation-native-440d-full-48169698680-1 to continuation-native-440d-progress-48459027523-1: restore key, fallback restore prefix, and save key.
2. The donor provenance comment changes from successful main dependency checkpoint to owned failed-build progress.
3. The adjacent comment changes from run 48169698680/1 at source 8dff0128950400292d98f16e584be93e058ac31e to run 48459027523/1 at integration 33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9.
4. The ZIP endpoint artifact ID changes from 16223281123 to 16362188600.
5. The pinned outer ZIP SHA-256 changes to 2c1dfb147524c5a905bb65510fa149a342447777fb1a58861807624cded96195.
6. The pinned outer ZIP size changes to 3633377173 bytes.

No other bytes change.

## Independent provider and published-source corroboration

The GitHub run-artifacts endpoint for run 48459027523 was fetched again and returns:
- artifact ID 16362188600;
- name lean-checkpoint-1;
- size_in_bytes 3633377173;
- digest sha256:2c1dfb147524c5a905bb65510fa149a342447777fb1a58861807624cded96195;
- created/updated 2026-12-10T03:28:20Z;
- expires 2026-12-24T03:27:35Z; expired false;
- associated head 87d18f3f94f9a21e5fa536735a00ac739db18929 on codex/continuation-native-seeded-440d.

The independently fetched run metadata reports run 48459027523, attempt 1, event pull_request, workflow .github/workflows/lean-ci.yml, status completed, conclusion failure. This is accurately described as failed-build progress, not a successful source proof.

The published original printed plan at commit 5e7cc5a4fa41b5db2b5a8bd14c6811913b892299, path docs/validation/continuation-native-continuity-440d/hosted-failure-48459027523/plan-as-printed.json, Git blob 71b00758acccb86e8119f596333b70397cad906b, records source_commit 33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9. It records 81 roots, action null and audits [], with base/comparison_base 3743428f6731f92240cbec759b8eb67904d9543e. This confirms the comment's distinction between the provider head and actual integration source; it grants no fresh-check acceptance.

The integration Git object was independently fetched: tree cfa76f97d68a0d1e428a951ff2e98a1e5a5149de, parents 57f24704ded209067fedc2274e8fd002353759b1 and 87d18f3f94f9a21e5fa536735a00ac739db18929.

## Preservation and safety of the narrow change

The already reviewed explicit contribution default and producer-identity marker are byte-identical. Common planner/build/checker invocations, conditional fresh selection, --jobs 1, --memory-mib 10000, timeouts, runner, permissions, checkout settings, archive-verification logic, packaging and upload format are unchanged.

The archive remains pinned by exact provider ID, outer size and outer SHA-256. The unchanged reader enforces the two-member ZIP inventory, excludes linked/directory/encrypted ZIP entries, validates the authenticated inner-checksum file, deletes the outer ZIP before staging, and invokes the unchanged common ci.py restore with the authenticated inner digest. That restorer validates full ABI/configuration identity, inventory and all members before installing missing cache files; it rejects conflicting existing files.

The three synchronized cache-prefix changes partition this donor generation consistently. A cache miss restores the owned failed producer's progress, while the downstream strict gate remains required by the explicit owned contribution. Restoration itself is not treated as mathematical acceptance.

## Decision and limits

APPROVE candidate e85e3fe7eceae7b5ba2bb0d2465fb1986126de0b as this exact eight-line donor/cache refresh.

No artifact contents were independently downloaded or reverified here. Provider metadata pins and the unchanged runtime verifier are the basis for the transport assessment; actual restoration remains a future runtime check. The frozen validation-base branch, exact new source union, actual future selected-root count, successful fresh receipts, and action acceptance are outside this narrow diff review and require their own recorded identities/results.
