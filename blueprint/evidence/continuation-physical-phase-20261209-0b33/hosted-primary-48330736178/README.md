# Historical c0d warm-run terminal observation

This packet records the completed GitHub Actions run **48330736178**, job **148438612885**, at exact source `c0d11667c07b310c17fec24e0b65c2e0e3784730`. The compiler step failed at 19:45:14 UTC on 9 December 2026, and the job completed at 19:45:48 UTC.

The actual errors were the five ReferenceComponentTest diagnostics concerning ambiguous `closedStrip`/the tangent-model inference and the LinearSlice line 57 simplification failure. LinearSlice also emitted the line 107 unused-simp warning. These are historical sources: the corresponding repairs were already published at `f37bc09ec48f6f8b545687b108be77903a987252`, and both repaired modules were observed building incrementally in the separately preserved 552 integration run. This run did not time out.

The compatible cache save succeeded. Artifact **16328320786** was published with **141,842 bytes** and the exact digest recorded in `failure-summary.json`. The pack reports `build_status = failed` and `complete_fresh_receipts = false`.

## Exact evidence and limits

`terminal-excerpt.log` preserves raw job-log lines 3081–3238, including every owned compiler error/warning, the final build failure, successful cache save, pack result and artifact publication. The complete raw log was retrieved and hashed as SHA256 `fda66207c4fcac6a688ec36324de47c9f95a4fb1e5c9d5ac60871b1bf9a59c48`; it has 495044 UTF8 bytes and is intentionally not duplicated in this bounded historical packet. The summary preserves all 20 owned incremental success lines and verifies the two failed source-file SHA256 values against the logged source plan.

No artifact archive was downloaded or revalidated. This packet does not assert strict fresh success, exhaustive audit success or action acceptance. The current 361 integration run remains separate and pending.
