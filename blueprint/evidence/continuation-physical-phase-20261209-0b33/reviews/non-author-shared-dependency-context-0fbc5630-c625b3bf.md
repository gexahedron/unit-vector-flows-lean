# Independent shared-dependency context review: primary0fbc and integrationc625

Date: 2026-12-09 UTC  
Reviewer: final_contract_review, independent non-author  
Purpose: resolve the shared dependency-context condition in the earlier integration-to-primary evidence coverage report. **This is bounded source provenance, not runtime or mathematical acceptance.**

## Conclusion and exact commits

The shared dependency context matches between:

| View | Commit | Root tree |
| --- | --- | --- |
| Working primary candidate | `0fbc56309c966c97167bdef67fca97538cd365c0` | `028f94cc1ea6e159c44ff643aa80d52e8b850a3b` |
| Integration | `c625b3bfbec928c72a1eb564e276fcdbd0368556` | `deabb43aebac9412125c098c87d7ec661f9cf493` |

All **3,090 shared non-owned Lean dependencies** have identical source blobs and modes. The 33 phase implementation files also match, as do the two original audits and CONTRACT.md: all 36 files of the primary phase namespace are retained exactly in integration. The adapter and integration audit are additional namespace files.

One shared peer Lean file differs between the complete repositories, but it is outside both selected import closures. The justified conclusion is equality of the shared dependency context, not equality of the whole repository trees.

## Method and graph binding

I independently compared the actual commits using nonrecursive Git trees, descending only through differing shared subtrees. Equal subtree hashes and modes establish preservation without fetching thousands of source files. The comparison covered the Lean tree, common tooling/configuration and lane metadata; evidence-only blueprint differences were outside this source comparison.

I inspected the [existing graph packet](https://github.com/gexahedron/unit-vector-flows-lean/tree/d92059a5f356a3e652b60f7b5110242a108cac14/blueprint/evidence/continuation-physical-phase-0b33/integration-graph-81c91c4f), including its comment-aware import analyzer, graph summary, final source binding and inventory index. The locally retained full inventory was independently rehashed:

- Bytes: 1,764,113.
- SHA256: `da49de67685a53273a4a5fa3a52901b553ec591c6773af1a75ceec6a4ae9e14a`.
- Actual integration order: 3,191 modules.
- Inventory rows: 3,193, including the two primary audits retained solely for comparison.

The packet's immutable source `81c91c4f762003d3ead701ddfbddbc6551236c89` and materialized source view `ecde03ad67782ded89a392540893baf809af5058` share JainFirst tree `3cace9addc0f62be635872ab7cd8179fd00ac37b`. Pruned comparison with current integration JainFirst tree `b1177757f9ca9f2164961384e087fb7b7b051d72` found only the seven previously reviewed owned repair files: CompactReference, LinearSlice, MovingReference, PaperPhaseContract, PhysicalPullback, ReferenceComponentTest and ReferencePhase. Their current project-import lists match the saved inventory exactly. No non-owned source or integration audit/adapter changed in that comparison.

I recomputed the two closures from the hash-verified inventory. Together with the current tree/import binding, this establishes the following current source-graph relationship:

| Scope | Project modules |
| --- | ---: |
| Primary 33 roots plus two primary audits | 3,125 |
| Integration 34 roots plus integration audit | 3,191 |
| Intersection | 3,123 |
| Shared implementation roots | 33 |
| Shared non-owned dependencies | 3,090 |

Integration adds 68 reachable modules and omits the two primary audit modules from its selected graph: **+10 original/main modules, +56 predecessor implementations, +EquationPredecessor, +EquationIntegrationAudit, −Audit, −NativeCoreAudit = +66**.

The ten added original/main modules are:

1. `JainFirst.Analysis.UniformBanachParameter`;
2. `JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach`;
3. `JainFirst.Pairwise.NativeTrineRestoredEquationModel`;
4. `JainFirst.Unconditional.ContinuationBreakingTraces.Compact`;
5. `JainFirst.Unconditional.ContinuationBreakingTraces.Core`;
6. `JainFirst.Unconditional.ContinuationBreakingTraces.Fixed`;
7. `JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces`;
8. `JainFirst.Unconditional.ContinuationBreakingTraces.Moving`;
9. `JainFirst.Unconditional.ContinuationBreakingTraces.Paper`;
10. `JainFirst.Unconditional.DiscEquationContinuity.Generic`.

These ten files already exist with matching blobs in the primary tree. They become reachable through integration's additional roots; they are not replacements for shared dependencies. The predecessor namespace retains tree `85fa6afba4e58826e0216eb71d47ec373f7e4391` from the pinned ce64 predecessor.

## Identical shared build inputs

The actual inputs at both current commits have these matching blobs and modes:

| Input | Blob |
| --- | --- |
| lean-toolchain | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| lakefile.toml | `8ca984471b85e5b56644f7aa12d55f988beb7f58` |
| lake-manifest.json | `91cb985e775b02a98ea5f72c4c696893702c6e03` |
| tools/lean/ci.py | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| tools/lean/lean_gate.py | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |
| AGENTS.md | `e33ee367a5dbb13ec8ec204b929b24eaa7781808` |
| JainFirst.lean umbrella | `d9698a334082fdb1a8f05445b4f116aae9bb6c95` |

The manuscript subtree also matches: `85edb565b6aaf3b0ab24785e317ec7f807007a30`.

Lane-specific workflows, evidence helpers and manifests differ according to their respective scopes. Integration also contains later-main peer additions. No shared common gate was modified. Equality of package/toolchain pins is source-input evidence; it does not by itself qualify actual compiler binaries or borrowed output artifacts.

## Out-of-closure Angular-file qualification

The sole shared Lean-file modification between the complete primary and integration source trees is:

`JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckPhysicalAngular.lean`

| View | Blob |
| --- | --- |
| Primary candidate | `aafdc1e39154128c615e10399460bafd71d6dd54` |
| Integration | `e4892fd7282d9aaef97a7c86928ed10d549605bd` |
| Pinned main0909 | `e4892fd7282d9aaef97a7c86928ed10d549605bd` |

I checked membership directly in the hash-verified full inventory: this module is absent from both selected closures and from the comparison inventory. Its difference therefore does not alter any of the 3,090 shared non-owned dependencies. Integration preserves the exact newer pinned-main version. Other new peer namespaces and files belong to the whole-tree difference, rather than to replacements within the shared selected dependency context.

## Pinned main preservation and landing limit

I independently compared current integration's Lean tree with pinned main `0909d32dacf62934dedf0df23351a2467ad19062`, whose JainFirst tree is `a401a3050c90e1338dcc21cdcd459356a7a58d0c`.

The only additions are the complete ContinuationEquationContinuity and ContinuationPhysicalPhase namespaces. Every pre-existing pinned-main Lean path, blob and mode is preserved. The phase namespace at integrationc625 is tree `3dfa9ab020d47d734bf8085f6835bf649f06b4a5`.

This establishes preservation of that immutable main snapshot. It does not assert preservation of whatever main contains at the eventual landing point. Final composition must be assessed against the actual landing main; this report neither replaces that review nor requires another runtime lane.

## Acceptance boundary

This resolves the concrete shared-source-context condition in the earlier [conditional coverage report](https://github.com/gexahedron/unit-vector-flows-lean/blob/618a33c90a316178302b74c345f12271a7984719/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/non-author-integration-primary-evidence-scope-c62f1e9c.md). It does not mark a primary workflow passed, translate integration receipts, or grant full-action acceptance.

Actual complete fresh receipts, source/output and dependency provenance, compiler identity, public types, expanded bodies, origins, recursive axioms, selected witnesses and the original paper contract still require the previously specified runtime and independent evidence review.

All comparisons were read-only. I did not edit source, gates, workflows or manifests, move active refs, run a compiler or mutate a runtime/cache. This report preserves the completed comparison; no additional comparison or test was performed to publish it.
