**Transfer checkpoint: 28 of 63 parts are attached. This directory is incomplete until transfer-state.json records all parts.**

# Exact original hosted evidence ZIP

This publication preserves run 48416602614 without recompression or omitted ZIP bytes. All frozen sources, reached compiler logs/receipts, failed and blocked statuses, inherited qualification, plans, helpers and fresh output families remain in the original artifact. Complete provider job text and available independent review are included as sidecars.

Run:

```sh
python3 assemble-provider-zip.py --manifest manifest.json --output evidence.zip
```

The script verifies each chunk's raw SHA256, byte count and Git blob SHA1/SHA256, the exact provider ZIP digest, its two-member inventory, and the inner TAR digest. It writes only a new output path. GitHub uses git_blob_sha1; sha256 hashes raw file bytes, and git_blob_sha256 records the alternate Git-object digest.

This publication covers the named hosted run only. The historical local archive is still incomplete, as its separate recovery/loss record states. Transport integrity does not imply Lean audit or mathematical acceptance. Private download-locator responses were not selected.
