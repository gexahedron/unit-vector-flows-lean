# Review of eight published local compiler receipts

## Result and source pin

The eight local pass records in [local-receipts-v3](https://github.com/gexahedron/unit-vector-flows-lean/tree/8d97f174ae83909a0a607e1d7e922d0c77c52904/blueprint/evidence/continuation-physical-phase-0b33/local-receipts-v3) are internally consistent and bind to the exact source bytes at commit `8d97f174ae83909a0a607e1d7e922d0c77c52904`.

I independently recomputed all **25 manifest-listed published file hashes**, the **eight target source hashes**, and **18 distinct directly recorded project source hashes**. Every comparison matched. The unchanged repository lean_gate.py hash also matches every receipt.

**This is a bounded diagnostic artifact review, not full proof acceptance or a compiler replay.** It does not certify the complete contribution, inherited artifact closure, final upstream attachment or exhaustive axiom audit.

Reviewer: `/root/paper_gap_audit`, 2026-12-09. I authored ReferenceFrame, ReferenceCovector and ComponentDerivative. This review checks source/artifact bindings and recorded execution claims independently; it is not independent mathematical acceptance of those authored proofs. Full hashes and checks are preserved in the [JSON companion](local-receipts-v3-8d97f174.json).

## Exact source and receipt checks

| Source | Recomputed source SHA256 prefix | Qualified original project modules recorded | Outputs recorded |
|---|---|---:|---:|
| Readout | `eec3ce791e025d2b…` | 7 | 6 |
| ComparisonContinuity | `881d019067a29e17…` | 6 | 6 |
| ReferenceFrame | `929556419edab2e3…` | 435 | 6 |
| RotationAlignment | `785866717eb959a7…` | 670 | 6 |
| Ray | `da6524e40f3b70c5…` | 0 | 6 |
| ReferenceCovector | `eae21ebabda0ec4a…` | 435 | 6 |
| ComponentDerivative | `650a0df3f7ef731d…` | 29 | 6 |
| FiniteProbeContinuity | `8539948d788fbb63…` | 0 | 6 |

The source hash for each target agrees with its individual receipt, the aggregate manifest and its own inputs_before entry. All ten additional project source files directly named by these receipts also agree with the reviewed repository sources, giving 18 distinct source-file checks in total.

Each receipt records:

- Exit code zero and inputs_stable=true.
- The strict flags `-DwarningAsError=true`, `-j1` and `-M3000`.
- Invocation through the current unchanged tools/lean/lean_gate.py.
- Exactly six hashes for the target's .olean, .olean.private, .olean.server, .ilean, .ir and .ir.sig outputs.
- The same compiler binary hash, consistent with the pinned Lean 4.36.0 toolchain declaration.
- An empty complete output log with the correct empty-file hash.

Every output hash agrees with the aggregate manifest. All eight qualification indexes agree with their aggregate copies and include their target in fresh_order. The qualified-original-project count is a count of the recorded project qualification inventory, not a count of all compiler/library imports or newly proved contribution roots.

ReferenceCovector imports the exact six ReferenceFrame output hashes recorded by the published ReferenceFrame pass. This consumer/producer link matches across the individual receipts.

The current gate's recomputed SHA256 is:

`83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`

The recorded compiler binary hash is:

`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`

The gate was rehashed from the repository. The compiler binary itself was not rehashed in this review.

## Published inventory and earlier output packet

All 25 file hashes listed in the aggregate manifest match the actual published UTF8 file contents: eight receipts, eight qualification indexes, eight empty logs and the README. The aggregate manifest is separately pinned by its exact Git blob `23486231ae9d2a481deb32a09177af0e3a1df85a`.

The earlier Readout/ComparisonContinuity packet is also present under local-early-passes. Its textual manifest agrees with the current source/compiler identifiers and all twelve recorded owned output hashes. GitHub lists its archive as 116,442 bytes. Its stated archive SHA256 is `fbd5197e7e3d84dde1aa12bc781453f661051845f2ecbaab9aa0aa8ffe8d15e7`.

I did not download or unpack that binary archive. Its presence and consistent textual metadata are distinguished from an independent check of the archive bodies.

## What the freshness records establish and what remains

The commands and qualification fresh_order fields record fresh compiler invocations. The receipts report successful exits, stable inputs and six owned outputs. These records are consistent with the claimed eight local passes and with the exact source bytes now reviewed.

The bounded publication does not independently reproduce every part of that execution:

1. inputs_before hashes and an inputs_stable boolean do not themselves replay the producer's before/after comparison.
2. Output hashes do not independently establish output generation times or deletion of earlier artifacts. The full eight-source output bodies and generation evidence are not contained in this directory.
3. Qualification indexes bind the original manifests by hash, size and inventory counts; they do not contain the full transitive qualification manifests or borrowed dependency bodies.
4. This review checked every directly recorded project source against the pinned repository, but did not rehash the full inherited compiler/library/project object closure.
5. The recorded compiler binary hash was checked for consistency, not against a freshly downloaded compiler archive.

The README and machine-readable acceptance fields already state these diagnostic limits. I found no inconsistent source binding, altered receipt, missing manifest-listed file or disagreement in the recorded output inventory.

Full acceptance still needs exact fresh checks of the intended final roots, exhaustive actual-origin/public-head/recursive axiom audits, and source-pinned run/attempt evidence with replayable artifact and dependency provenance. The eight successful source records alone do not accept the entire physical phase contribution or its upstream selected-family attachment.
