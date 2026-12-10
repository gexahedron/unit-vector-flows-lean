# Original failed geometry validation: 48599480677, attempt 1

This ledger preserves the completed hosted failure for immutable proof `c38d73c2da31348b3e3bc2646d3972d9ec6c4ca7` and orchestration `728f319b6164411f895ce01a11cf1d2fb402cb87`. The incremental build failed. No scoped fresh receipt or fresh audit was produced; the continuation sliced-inverse action remains Open.

The complete original decoded job log is preserved as ordered literal UTF-8 parts under `full-job-log/`. Concatenating the manifest's parts without separators reconstructs exactly 174,534 bytes with SHA256 `2baf9bdb47ce857a073663dbe71258572c1f5a283b8e292230e7a76a28177456`. Every part is below 40,000 bytes and follows original line boundaries. The manifest binds individual and complete byte hashes.

The three compiler records under `readable/run/` were recovered from the original completed job-log stream and match the exact byte counts and SHA256 values in its printed inventory. `readable/index.json` preserves that original printed payload. The terminal API responses and small-artifact object are original decoded API text. `workflow.yml` and the separately labelled `public-source/` copies are the exact immutable public bytes used by the run.

The small readable ZIP is identified by original API metadata and a retained file reference, but local extraction was unavailable. The ZIP and its other members have not been independently rehashed or replayed here. Public source copies are not labelled as extracted members. The large progress archive was not downloaded. `RECOVERY.json`, `PUBLICATION.json` and the part manifest are derived records, not producer receipts.

The actual diagnostics are five unused finite-dimensional-instance warnings in ReadoutGeometry, an opaque `fiberDerivative` simp error in RegularityReadoutCompact, and `closedStrip` versus `Floer.closedStrip` mismatches in ReadoutFrameChange. The previous ReadoutGeometry type and kernel errors are absent. RelativeStateDerivative and RegularityReadoutMoving built incrementally; these builds are progress only.

The original log is authoritative. This documentation-only commit changes no production source, workflow, compiler option, controller, manifest or 11-root validation scope. It neither repairs the proofs nor counts incremental progress as acceptance.
