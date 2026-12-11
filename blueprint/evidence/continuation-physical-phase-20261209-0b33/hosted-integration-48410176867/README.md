# Full integration failure at source e422929e

This packet preserves run **48410176867**, job **148683289675**, at exact source `e422929e8f5cdd655307041c5e68370f1b54d6d0`, tree `782a69147e0a2ed937ee3e545b624e8c7e6fb8a9`. The corresponding primary candidate is `c3222ae0ee850c41b8d6eddec8f49650c4a966bc`.

The combined compiler/fresh step ran from **21:37:54 to 21:42:20 UTC** on 9 December 2026 and failed. The job completed at **21:44:04 UTC**, after preserving compatible cache progress and publishing its artifact.

## Actual compiler result

`PaperReferences` built incrementally at **21:42:19 UTC**, taking **252 seconds**. Its exact compiled source is blob `73872f7c99db1627ef05c0d9b9586c24a417af87`, SHA256 `c54b15e6bf20324bf98292aeb3ce17def19e6be71e6bb2c989e30058a7202a58`.

Exactly four owned errors remain:

| Module | Locations | Diagnostic |
| --- | --- | --- |
| CompactNativeContinuity | 84:30 and 253:30 | ambiguous `closedStrip` |
| MovingNativeContinuity | 107:30 and 284:30 | ambiguous `closedStrip` |

The compiler lists the alternatives as the original `Pairwise.closedStrip` and `Floer.closedStrip`. There are no owned Lean warnings or deterministic timeouts. The earlier missing-coordinate/binder cascades are absent.

## Evidence binding

`job.log` is the complete verbatim decoded terminal log: **127194 UTF8 bytes**, **1035 lines**, SHA256 **`fdfcd9934f5711c9f04427bf85b5cee9ae422e2c83a793878de8e27173f97c15`**. The root independently reported the same hash and byte count. The summary binds all three relevant exact source blobs and independently recomputed SHA256 values to the source plan printed by this run.

The compatible cache was saved under `phase-0b33-46bc52e7df9951794fac271d46a5013a-equation-integration-e422929e8f5cdd655307041c5e68370f1b54d6d0-1`. Artifact **16336734143** has **159,019 bytes**, digest `a3bc7d490280b933e1073655a89c5d9d914faf4ef151c285b461f41cc6d14f1c`.

The pack explicitly reports `build_status = failed`, `complete_fresh_receipts = false`, and `audit_inventory_corroborated = false`.

## Acceptance limits

The new PaperReferences build is incremental evidence. Complete strict fresh receipts and exhaustive 265-head integration acceptance remain pending. No artifact archive was downloaded or independently inspected. No source, hypothesis, budget, job-control or action-status changes were made while preserving this packet.
