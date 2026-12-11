# Primary-only landing path inventory — 9 December 2026

## Concrete result

The source tree at working primary `0c070b3b27c54d20a9cc7100c03f48070f520959` is already **entirely additive within owned paths** relative to its actual merge base `8d2411481b4f539698d0c0592dde4d02e58098c8`. No pre-existing file is modified or deleted. A complete shallow-Merkle comparison established this; the 300-file capped compare response was not used as an exhaustive inventory.

Against reviewed current main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`, all **45 inspected leaf-or-subtree destinations are absent**, so the primary payload requires no existing-file overwrite. The payload can be represented by **10 exact Git tree entries**: one phase source tree, six individual primary control files, and three owned evidence/docs trees.

The companion [JSON inventory](primary-only-landing-0c070b3b-on-14389c1b-20261209.json) contains every path, mode and Git object SHA, the complete 36-file phase source expansion, collision results, separate dated evidence supplements and exclusions. It is a review artifact, not a new executable acceptance gate. No candidate commit/tree/ref has been created.

## Source payload

Copy exactly `JainFirst/Unconditional/ContinuationPhysicalPhase/`, tree **`993b7810525c451a3ec9319b8799e5d976446681`**, from the working primary. Its 33 implementation files are:

`CompactAlignment.lean`, `CompactContinuity.lean`, `CompactNativeContinuity.lean`, `CompactPhase.lean`, `CompactReference.lean`, `CompactTube.lean`, `ComparisonContinuity.lean`, `ComponentDerivative.lean`, `ComponentTest.lean`, `DualContinuity.lean`, `FiniteProbeContinuity.lean`, `LinearSlice.lean`, `MovingAlignment.lean`, `MovingContinuity.lean`, `MovingNativeContinuity.lean`, `MovingPhase.lean`, `MovingReference.lean`, `MovingTube.lean`, `NativeContract.lean`, `NativeParameterPullback.lean`, `NativePhaseContinuity.lean`, `NativeProbeContinuity.lean`, `PaperPhaseContract.lean`, `PaperReferences.lean`, `PhysicalPullback.lean`, `Ray.lean`, `Readout.lean`, `ReferenceComponentTest.lean`, `ReferenceCovector.lean`, `ReferenceFrame.lean`, `ReferencePhase.lean`, `RotationAlignment.lean`, `SourceProbes.lean`.

Retain the original primary companions exactly:

| File | Git blob |
|---|---|
| `Audit.lean` | `d55f28b55dc63b84199402ab719f28422d5b1d13` |
| `CONTRACT.md` | `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa` |
| `NativeCoreAudit.lean` | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` |

The existing primary contribution manifest matches all 33 implementation files plus the two audits, with no missing or extra Lean file. CONTRACT is the one additional non-Lean source-contract file.

**EquationPredecessor.lean and EquationIntegrationAudit.lean are absent from this primary tree and are excluded.** The peer `ContinuationEquationContinuity/` namespace is also absent from the primary additions and must not be grafted.

The primary-only API therefore remains the primary supplied-family/predecessor reduction. This inventory includes no selected-equation adapter or phase-action promotion.

## Primary controls to retain individually

| Exact path | Git blob |
|---|---|
| `.github/workflows/continuation-native-core-check-0b33.yml` | `33ddf52bd7fad146710b0ee9f4c11a485ce41320` |
| `.github/workflows/continuation-physical-phase-check-0b33.yml` | `b578e46c5acce220e5ab8480f2da86f2b025bea2` |
| `tools/lean/continuation_native_core_evidence_0b33.py` | `54cdd9685b39aee7b0abe47abcca74f129cb4778` |
| `tools/lean/continuation_phase_evidence_0b33.py` | `80cbddb1837e6760645a3dc88dd1b6e4510d75e9` |
| `ci/lean/contributions/continuation-physical-phase-20261209-0b33.json` | `4ee29f3caf0fd1a74cafef05e968093a3c0f9d1b` |
| `ci/lean/diagnostics/continuation-physical-phase-native-core-0b33.json` | `3c893ef585b78c7d14880963a314f05f85dde1d9` |

The diagnostic manifest retains its explicit 12-owner native-core-only scope and `full_action_acceptance: false`. Its presence does not substitute for the complete contribution check.

No integration-only or isolated-verifier workflow, tool or manifest belongs in this positive list. There is no identified final need to install those isolated controls on main.

## Existing owned evidence and docs

| Exact subtree | Git tree |
|---|---|
| `blueprint/evidence/continuation-physical-phase-0b33` | `b63f43e8be19c41869733ba0afb182875f0c4a82` |
| `blueprint/evidence/continuation-physical-phase-20261209-0b33` | `e3763ed28a67e7a272a98b9be4590dcbf82c1ff5` |
| `docs/validation/continuation-phase-slice-20261209-0b33` | `ffd1d8dc3d710372160a43ae46583ea525a2abea` |

These exact primary trees preserve existing failed/incomplete diagnostics, successful bounded receipts, historical source pins and reviews with their original labels. They do not establish a new complete build result.

Evidence checkpoint `56525fc59a0e62215aa0789e0e61740715ce7e86` adds exactly four further dated files over producer source `36152f9966cc77f7e13be7c58d9f74af4312dcac`; their exact blob entries are listed separately in the JSON:

- `hosted-integration-48379818451/README.md`
- `hosted-integration-48379818451/failure-summary.json`
- `hosted-integration-48379818451/job.log`
- `reviews/non-author-normalization-repairs-0c070b3b.md`

All four are under the owned dated evidence prefix. They may be overlaid after the primary dated tree as failure/source-repair-review evidence, not as a passing run. The two already-read current-main preservation/provenance reports at helper commits `7ad787f1` and `83b2dff9` are also pinned separately for evidence-only retention.

Later verifier recovery output, emitted public types/bodies, exact import-closure results or accepted artifact reviews should be copied **only as dated evidence with their exact producer/source pins**, after they exist and are reviewed. No unnamed future output is counted in this fixed inventory. Do not graft the isolated verifier workflow/tool or its branch history merely to retain its results.

## Preserve current main; exclude history

Use then-reviewed current main as the sole parent of any eventual graft commit, recording primary/source/evidence pins in its metadata instead of importing primary/helper/integration/predecessor histories. No such commit is created here.

Neither exact predecessor `ce64be11` nor isolated source composition `81c91c4f` is an ancestor of the working primary, according to the queried comparisons. The primary tree is clean; nevertheless a fresh main-parent graft is the concrete route that avoids pulling review or integration histories into the delivery.

No listed destination conflicts with reviewed main, but all surrounding directories are shared. Graft the exact namespace/files, **not whole copies of** `JainFirst`, `.github`, `tools`, `ci`, `docs` or `blueprint`.

In particular, preserve current main's:

- Peer Lean sources, including the changed disc RadialFromCapture/Shell files and the newly merged ContinuationJets namespace.
- Current coordination and catalogue/manifest records, milestone/rendered graph files and complete-source audit. Do not replace these shared publication files from the older primary tree.
- Accepted disc preglue and Conditional physical-jets publications, all peer claims, common gates/workflows/configuration, manuscript, AGENTS and `JainFirst.lean`.

Only new owned paths are needed for this primary payload. Recheck destination absence against actual main at landing; this review is pinned to `14389c1b`.

## Remaining conditions and boundary

Complete original-artifact, type/body/origin/axiom and independent contract review remain pending. Exact current source-closure membership of `DiscCollarPreglueCloseness.RadialFromCapture` and `Shell` also remains unresolved; no absence is inferred from partial plans, inherited artifacts or remaining-build lists.

PR #134's separate blocked archive disclosure is neither bypassed nor included. The selected-equation integration retains its own provenance and acceptance boundary.

Only this review packet is saved on the reviewer's helper. No proof/control/source edits, main/primary/integration ref changes, status changes or compiler run occurred. The reviewer authored some phase support and integration tooling; this inventory is source/provenance review, not independent non-author mathematical or compiler acceptance.
