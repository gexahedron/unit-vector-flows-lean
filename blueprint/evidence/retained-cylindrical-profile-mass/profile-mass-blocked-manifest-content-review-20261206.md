# Exact blocked historical manifest: content review

**Finding:** the exact 149,721-byte gzip rejected by automatic approval contains only a historical build manifest. No secret, source/log/receipt body, environment snapshot, personal document or hidden auxiliary payload was found. This supplies content evidence for a fresh approval assessment; it does not grant upload approval. No upload or repository change was performed.

## Exact bytes and original producer

- File: `blueprint/evidence/retained-cylindrical-profile-mass/history/runs/47661730222/original-manifest.json.gz`.
- Compressed SHA-256: `d721a9b841c18b146a39cad5608764e56ae150618767a8790c65cc8e72427694`.
- Decompressed JSON: 841,813 bytes; SHA-256 `c34d086957ed954892614f400be00c7dea6952e70c3a79b823e479a3664eefc6`.
- Decompressed bytes exactly equal `manifest.json` from the original run-47661730222 artifact ZIP. That ZIP still matches provider artifact `15992863360`, its recorded size and SHA-256 `80c376eb7edc3d6764a837dd51d68a63a23a0f0f74bb31019769e3b6e1afc4bc`.
- Exactly one complete gzip member; zero flags, zero timestamp, no filename/comment/extra field, no trailing data. Strict JSON parsing found no duplicate keys or trailing payload.

## Complete schema and values

The root has exactly eight keys: `candidate_complete`, `compiler_sha256`, `files`, `run_attempt`, `run_id`, `schema`, `scope`, and `source_commit`. `candidate_complete` is **false**, correctly retaining the failed historical checkpoint. The run is `47661730222`, attempt `1`; the source is `5178365d794227a56fdb22f372ff243a51d2a03e`; the compiler is the already recorded Lean-binary SHA-256. `schema` is `cylindrical-profile-mass-evidence/v1`. The fixed `scope` string describes target artifact inventories, project receipts/logs, inherited external caches, and the requirement for independent review. There is no arbitrary metadata field.

`files` has **4,801 entries**. Every value is exactly `{"bytes": nonnegative integer, "sha256": lowercase 64-hex digest}`. Every key is a canonical relative ASCII path of 14–149 characters. Full path grammars and category counts are recorded in the accompanying JSON. They consist only of compiler log/receipt names, hash-suffixed historical receipt names, bootstrap inventory/log names, the twelve helper/workflow names, six owned Lean source names, eighteen owned compiled-output names, and the fixed run-record names. **Only their names, lengths and digests are present; none of those files' contents is embedded.**

All names reject absolute paths, parent traversal, unusual characters and unrecognized path forms. The complete decompressed text has zero hits for private-key headers, GitHub-token forms, AWS access-key forms, credential assignments, authorization/bearer headers, email addresses, or home-directory paths. The structural restriction to the complete schema and typed values is the primary basis for the finding; the pattern scan is an additional check. The remaining disclosure is the intentionally enumerated project file/module inventory and ordinary compiler/source/run provenance.

## Sibling and main archive are distinguished

The sibling run-47657528448 manifest has the same restricted schema: **4,581 entries**, 142,665 compressed bytes, SHA-256 `def76b9119965d1a39ea0683d24a035dd62a143c4f5d9014f8ab3313827c8183`. It likewise exactly matches its original provider-bound ZIP manifest, has no hidden gzip fields or extra payload, and passes the same complete path/type and pattern checks.

The main `dependency-evidence.json.gz` is a different kind of file: **10,466,689 compressed bytes**, SHA-256 `cdfd9041812ace1fbd32c519b81a6f9e350bd10934303444a20341f6c257b78f`, expanding to **87,752,849 bytes**. Its 6,262 values are actual UTF-8 evidence file contents: 3,086 JSON records, 3,159 logs, eight Python helpers, six Lean sources, and one each TOML, YAML and text file. Every entry's bytes match the accepted run-47664619803 artifact manifest. A whole-content scan found zero private-key headers, GitHub tokens, AWS access-key forms, literal authorization bearer values or credentialed HTTPS URLs. This data-class/credential-pattern inspection does **not** make it a metadata-only manifest or establish that arbitrary CI/source/log text is free of every possible sensitive item. Its publication should be assessed on its actual content classes, separately from the narrowly cleared manifest.

## Limits and policy boundary

This review is bound to the exact hashes above. It neither changes the rejected operation nor recommends an encoding, transport or tool workaround. Any further upload remains subject to ordinary approval review. No sensitive value was printed or copied into this report.
