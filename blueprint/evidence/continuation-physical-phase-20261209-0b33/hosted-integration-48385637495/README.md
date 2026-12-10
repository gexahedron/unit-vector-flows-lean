# Full integration failure at source 36152f99

This packet preserves the complete terminal log of GitHub Actions run **48385637495**, job **148595233027**, at exact source `36152f9966cc77f7e13be7c58d9f74af4312dcac` (tree `d84c127cf9222a1a84374c1d20c5388f8c549704`). The working primary candidate is `0c070b3b27c54d20a9cc7100c03f48070f520959`.

The combined compiler/fresh step ran from **19:28:49 to 21:14:41 UTC** on 9 December 2026 and failed. The job finished at **21:16:23 UTC**, after successfully saving compatible progress and publishing the bounded artifact.

## Actual compiler frontier

The previous normalization repairs advanced the incremental build:

- `CompactPhase` built at **19:30:36 UTC** in **99 seconds**.
- `MovingPhase` built at **19:33:37 UTC** in **280 seconds**.

Only three owned modules produced source errors:

| Module | First diagnostic | Error count |
| --- | --- | ---: |
| CompactNativeContinuity | line 46:7, unknown `ChordFlowCoordinates` | 25 |
| PaperReferences | line 56:43, unknown `ChordFlowCoordinates` | 20 |
| MovingNativeContinuity | line 69:7, unknown `ChordFlowCoordinates` | 33 |

The later unknown-variable/readout/universe errors and deterministic 4,200,000-heartbeat diagnostics follow the failed initial identifiers and binders within those elaborations. They are preserved in full, without replacing them with a speculative mathematical diagnosis. No owned Lean warnings were emitted.

## Source and evidence binding

`job.log` is the complete raw decoded job log: **154507 UTF8 bytes**, **1249 lines**, SHA256 **`6e20f22f6b3ebd0ddd39cf2571266eecabad9b1fdc8be76ddbb340664d0aa8d8`**. The summary independently binds the exact Git blobs and SHA256 values of both newly built modules and all three failed modules to the source plan printed by this same run.

The cache was saved under `phase-0b33-46bc52e7df9951794fac271d46a5013a-equation-integration-36152f9966cc77f7e13be7c58d9f74af4312dcac-1`. Artifact **16335974157** has **162,052 bytes** and SHA256 digest `082c1b08973c1219de0a1f95939dc79d23df9cdd5a94ac20b6842b8a65cfeb93`.

The pack reports `build_status = failed`, `complete_fresh_receipts = false`, and `audit_inventory_corroborated = false`. Its exact metadata and all job steps are retained in `failure-summary.json`.

## Acceptance limits

The two successful module observations are incremental build evidence. This packet does not establish strict fresh receipts, exhaustive 265-head audit acceptance, or completion of the action. Artifact archive contents were not downloaded or independently verified. No source, hypothesis, compiler-budget or status change was made while preserving this evidence.
