# Durable ordinary-coherent evidence

This package preserves the already accepted independent review for proof 1d3523cb444d772d524f7ac821d1b3bde323a6bc, helper 8b746b2ab7855c26b802a2fd9249c4abfa4e73a0, run 47737457994, attempt 1.

1. Authenticate index.json through its integration Git commit; verify every file against files.

2. The JSONL bundle decompresses with Python lzma or xz. Each line has only path and base64; decode with base64 validation into a new directory, enforcing canonical relative paths, no links or duplicate paths, 50000 records, 512 MiB per file and 4 GB total.

3. Check restored files against readable/evidence/manifest.json; restore manifest.json itself from its bundle record and check original_artifact.manifest_sha256. The only missing original regular files must be the exact excluded_target_artifacts inventory.

4. The bundle retains every other original evidence byte, including complete project receipts, source/import closure snapshots, source copies, helpers and configurations. The readable copies are byte-identical conveniences, not replacement evidence.

5. To rerun the original independent check, obtain the original ZIP identified by original_artifact and match its size/SHA256. Run python readable/review/verify-evidence.py --freeze readable/review/freeze.json --provider readable/review/provider.json --evidence /path/to/evidence.zip --report /path/outside-the-evidence/new-review.json.

6. To reproduce this durable package, obtain the authenticated original independent-review materials, then run python pack-durable-evidence.py --review-dir /path/to/review-materials --out /path/to/new-directory. XZ uses fixed parameters and no timestamps; byte reproduction assumes the same Python/liblzma encoder.

7. The original ZIP container and 78 compiled outputs are not retained. This package cannot reconstruct them or rerun the verifier without the original ZIP. Their exact hashes/sizes remain recorded. No new mathematical acceptance or blueprint status is granted.
