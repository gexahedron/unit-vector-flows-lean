# Independent review of the 9df geometry metadata reintegration helper

Reviewer: /root/frontier. Implementation author: /root/paper_audit. This is a read-only source review; the executor is offline, so no independent Python compilation, helper execution, Lean run or publication is claimed.

## Exact versions

- Script ci/reintegration/reintegrate_geometry_f409.py: Git blob 20233f0cc45db6804e1276f22729cec0861efa7e; SHA256 c98c575fcc2ef33604ec9ca263966bd3860c246ccf87d39575ea1bbab93591be; 21010 bytes.
- Workflow .github/workflows/jain-f409-geometry-metadata-reintegration.yml: Git blob 7e66f73b1b8ac468f9f623822e69798545794990; SHA256 bbad065fc4e9d7fb69b5049b1ca21f2b00cb79bbc36d4d90b1c60372f6b448c2; 2154 bytes.
- Metadata base: 9df401e25f9ed065e8298a6f724fd90acf98836d; tree e49d1b8a322dcc37abc3a5d0bd70eac22c1e2e31.
- Accepted package: 8bf6d8b0b6b11dd8619d830125db55b745bd0b60.
- Accepted compiler proof: f1fcd301b87de447b7443ea20cfeda11ec55df67.
- Unchanged accepted metadata helper SHA256: f1d60b8ad1c4922d17816bb380c689226704164cf38d840e859d3940db255be7.

Both final source strings were independently fetched and Git-blob/SHA256 checked. The final script equals the previously reviewed dfc60a011343dac66b594226edc3f1619b7cf5af string after exactly four replacements: metadata commit, metadata tree, reintegration-9df output prefix, and the ordered-inventory predicate. The final workflow equals the previously reviewed 52ebb862aa8635ba8e27c2500fd4084146d46442 string after only the metadata checkout SHA and the two metadata-9df labels.

## Findings

One concrete omission in the earlier version was corrected: comparing only sets of action IDs did not explicitly preserve their original array order. The final list(current) == list(prior) predicate preserves inventory and order because snapshot_nodes builds insertion-ordered dictionaries and rejects duplicate IDs. All other action records are compared exactly; the owned action changes only status/files/evidence, and the original mathematical contract remains checked.

The script pins the original main tree, accepted package, proof and unchanged accepted metadata helper. It bounds copied paths to the five accepted sources, their single-action manifest and evidence package; rejects overwriting existing main paths; checks existing Lean/config/manuscript identities; preserves all four frozen files and other coordination text; and rejects unexpected output paths, deletion, nonregular files and changed existing modes. It actually runs the accepted helper and current blueprint builder and requires both to succeed. The workflow has read-only repository permissions, nonpersistent checkout credentials and no commit, push or ref-update command.

The export codec preserves Python splitlines(keepends=True) semantics. Large changed spans use offsets in UTF-16 code units of the complete original string; strict decoding rejects a split surrogate pair. The producer independently reconstructs every result and checks exact after bytes. Every changed row binds the original and new Git blobs, byte count, SHA256 and mode; accepted identical package files reuse their existing Git objects. The complete ASCII JSON envelope is capped at 2 MiB before base64 chunking and is bound by a whole-envelope digest, numbered chunks and an ending digest.

No further source-level blocker was found. Successful hosted execution and independent reconstruction/provider verification are still required before these output bytes are integrated. This helper supplies bookkeeping and an actual blueprint build, not a new compiler acceptance or a change to the accepted proof.
