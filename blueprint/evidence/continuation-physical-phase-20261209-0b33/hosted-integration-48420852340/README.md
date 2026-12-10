# Full integration failure at source 5192625b

This packet preserves the complete terminal log of **run 48420852340, attempt 1, job 148721410441**, a `push` run of workflow `.github/workflows/continuation-equation-phase-integration-check-0b33.yml` (workflow ID **446940646**).

The exact producer is `5192625bbbd7b4fbcc697c7ec855724b92cd1542`, tree `ae0dc2876be0a353b03bc6db879ffa5b79b327ab`. Its primary source is `22ae26adfe77c13985f3ca9af270aec517201d19`, tree `612451d99921747483fe5fc558cc4dfca6f269f2`. Later evidence-only descendants are not substituted for this producer identity.

The compiler/fresh step ran from **22:46:17 to 22:48:49 UTC** on 9 December 2026 and failed. The job completed at **22:49:34 UTC** after cache preservation and artifact publication.

## Actual compiler frontier

`PaperPhaseContract` built incrementally at **22:48:40 UTC**, taking **136 seconds**. The exact compiled source is blob `00d1e51b4b3bcd13ef13c659b38b5eb24e459581`, SHA256 `a9b6b52e2608fe0240a722901e75e6595409881793ee3b4dd2f76d6b0a73774d`.

The only failed owned module is `EquationPredecessor`, with **20 errors**:

- Lines 91/92 and 145/146: unknown `ChordFlowCoordinates`, followed by failed-binder and missing-adapter diagnostics.
- Line 131: ambiguous `movingAssemblyBaseNormedGroup`, with the original Frames and EquationContinuity namespaces listed as alternatives.
- Lines 298, 302, 306 and 310: unknown `paperEnd`.

There are **zero owned Lean warnings** and **zero deterministic timeouts**. No new source edit was made for this evidence task.

## Exact evidence binding

`job.log` preserves the complete raw decoded terminal log: **132261 UTF8 bytes**, **1074 split lines**, SHA256 **`1dd088352f26ffb1877f8a62d21665e5d92905626114d9b0db455f56f380ccde`**. The root independently reported the same hash and byte count.

The summary binds the compiled PaperPhaseContract source and failed EquationPredecessor source to their exact Git blobs, independently recomputed SHA256 values, and the source plan printed by this run.

Compatible cache progress was saved under `phase-0b33-46bc52e7df9951794fac271d46a5013a-equation-integration-5192625bbbd7b4fbcc697c7ec855724b92cd1542-1`.

Original artifact **16344855195** has **159,689 bytes**, ZIP digest `881333cddd24573cf130e2d4c7bd7db175d64b36e4d697323ec3200238e480f7`. The inner evidence pack reports **140,494 bytes**, SHA256 `71b0d201ff982f868512205b6f11e9d7cd4c833db1425589a7339dc2d5e958d9`.

## Acceptance limits

The PaperPhaseContract success is an incremental observation. The pack reports `build_status = failed`, `complete_fresh_receipts = false`, and `audit_inventory_corroborated = false`. Complete strict fresh and exhaustive 265-head integration acceptance remains pending.

No raw archive was downloaded or republished, and no artifact verifier was invoked. Artifact metadata and pack hashes are exact observed values, not an archive-content acceptance claim. No source, hypothesis, budget, compiler or job-control changes were made while preserving this packet.
