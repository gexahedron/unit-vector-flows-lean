# Actual collared class: portable build certificate

Frozen proof source: `b14a17d1d2d8d0c93267080b0a2d1d783ad6c969`.

The payload preserves 5,958 regular files, including all 102 actual fresh owned output bodies, the unchanged common compiler receipts and raw logs, complete input/source/runtime provenance, and the independent reviews. Inherited binary caches are referenced by their authenticated inventories; they are not duplicated in this certificate.

Compressed payload: 47,589,929 bytes in 46 ordered raw parts of at most 1 MiB. SHA-256: `1fdc02213b9d6229b3debeffe69a734d859d943b94bd404fb55a6eb52bc88854`.

From this directory, verify all part hashes, the whole compressed payload, and every regular archive entry:

```bash
python3 preserve_fresh_evidence.py verify .
```

To verify and extract into a new directory:

```bash
python3 preserve_fresh_evidence.py verify . --extract /absolute/new/extraction-directory
```

The byte verifier does not rerun Lean or decide mathematical acceptance. The outer verification record binds this manifest, index, and the separate mathematical and executable reviews without a circular archive hash.
