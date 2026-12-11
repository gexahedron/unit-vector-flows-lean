# Full integration failure at source 0e2dbe9f

This packet preserves the complete terminal log of run **48413426335**, job **148694927979**, at exact source `0e2dbe9f13c0ee7ce0ffb13b9c59342b2d561656`, tree `3531c203426945cbd00499b714f5272b032bbb5b`. The working primary candidate is `7811e3f787173a2f748e32bf850ab83c0057bea7`.

The combined compiler/fresh step ran from **22:17:05 to 22:22:30 UTC** on 9 December 2026 and failed. The job completed at **22:23:30 UTC**, after saving compatible cache progress and publishing the bounded artifact.

## Actual compiler frontier

The four proof-local closed-strip qualifications advanced the incremental build:

- `CompactNativeContinuity` built at **22:18:59 UTC**, taking **105 seconds**.
- `MovingNativeContinuity` built at **22:21:44 UTC**, taking **270 seconds**.

The only failed owned module is `PaperPhaseContract`. Its first error is **line 167:7: unknown `ChordFlowCoordinates`**. Missing-coordinate diagnostics recur at lines 264, 351, 352, 435 and 436; failed-binder, unknown-constructor and universe diagnostics follow. The complete log contains **39 owned errors**, **zero owned Lean warnings**, and **zero deterministic timeouts**. No errors from EquationPredecessor or audits are claimed: those downstream consumers have not been accepted by this failed build.

## Source and evidence binding

`job.log` preserves the complete raw decoded terminal log: **141687 UTF8 bytes**, **1149 lines**, SHA256 **`388d04e22da5047e25622d69f1eea44d4a647ecb4a880bc28058122fd21727c4`**. The root independently reported the same full-log hash and byte count.

The summary independently binds the exact source blobs and SHA256 values of both newly built native modules and the failed PaperPhaseContract module to the source plan printed by the same run. The failed module is blob `8c9e9744541db6b7852aefee8445fbfc108b19b6`, SHA256 `9e601688858f9516a920a7394e8af72f4826f1067e483349f24095d3b61e5292`.

The cache was saved under `phase-0b33-46bc52e7df9951794fac271d46a5013a-equation-integration-0e2dbe9f13c0ee7ce0ffb13b9c59342b2d561656-1`. Artifact **16342220853** has **161,706 bytes**, digest `1b96e70b4304a7fa7f86f414fb0189e3fd0747c46e9e0cc6ba61cbd8a2e329d9`.

The pack explicitly reports `build_status = failed`, `complete_fresh_receipts = false`, and `audit_inventory_corroborated = false`.

## Acceptance limits

The new native-module builds are incremental evidence. Complete strict fresh receipts and exhaustive 265-head integration acceptance remain pending. Artifact archive contents were not downloaded or independently verified. No source, hypothesis, budget, job-control or status change was made while preserving this packet.
