# Original failed ordinary splice validation: 48595970110, attempt 1

This ledger preserves the completed hosted failure for immutable proof `2a420b3236e02d3cab674b3a53b48970b82c8aea` and orchestration `54f24a8cd6b3d307e4a73b0b0175f5fc588dde19`. The incremental build failed. No scoped fresh receipt or fresh audit was produced; the continuation sliced-inverse action remains Open.

The complete original decoded job log is preserved losslessly as ordered literal UTF-8 parts under `full-job-log/`. Concatenating the manifest's parts without separators reconstructs all 156,648 original bytes with SHA256 `58105f1a3d9d5879a7641af11621ee106bea2afc114f5680189eae162c722286`. Each part is below 40,000 bytes and follows original line boundaries. The manifest records individual and complete hashes.

`readable/run/plan.json`, `readable/run/summary.json`, and `readable/run/logs/incremental.log` were recovered from the original completed job-log stream and match the exact byte counts and SHA256 values in its printed readable inventory. `readable/index.json` preserves that printed inventory payload. The three terminal API responses and the small-artifact object are original decoded API text. `workflow.yml` is the exact reviewed public orchestration workflow. The separately labelled public-source copy is the immutable recovery source that actually failed.

The small readable ZIP is identified by its original API metadata and retained file reference, but local extraction was unavailable when this ledger was written. The ZIP and its other members have therefore not been independently rehashed or replayed here. The source copy is not relabelled as an extracted artifact member. The large progress archive was not downloaded. `RECOVERY.json` and `PUBLICATION.json` are derived records, not producer receipts.

The actual diagnostics are two local-function type mismatches and an unused `DecidableEq E` instance in `NativeContinuationPreglueOrdinarySpliceRecovery`. The original log is authoritative. The earlier ambient-parameter, domain and zero-feature errors are absent from this run. This ledger does not guess a repair or change any theorem, assumption, compiler option or gate.

This commit changes documentation only. It does not change production sources, workflows, controllers, the contribution manifest, or the seven-root validation scope.
