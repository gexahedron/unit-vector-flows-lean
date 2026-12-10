# Independent original-contract review: moving continuation coefficient labels

## Review state

- Action: `capped-weights--continuation-moving-track-labels`.
- Source baseline: `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.
- Review date: 2026-12-09.
- Reviewer: independent `paper_audit` subagent, separate from the implementation and audit authors.
- Current result: inherited `Geometry.lean` and `NativeView.lean` and the new `OriginalContract.lean` pass the source-level mathematical and original-object review described below. The exact `Audit.lean` and expected-head inventory pass independent source-level audit-design review. Existing `Paper.lean` was reviewed as a reference but is outside the proposed fresh-check implementation scope. No fresh compiler acceptance, executable axiom-audit acceptance, or blueprint promotion is granted by this report at this checkpoint.

The reviewer inspected the complete inherited `Geometry.lean`, `NativeView.lean` and `Paper.lean`, the new `OriginalContract.lean`, the relevant definitions of the installed common labels and characters, the original relative moving tracks, the signed continuation-square class, the puncture-removal outcome, and downstream class consumers. No peer source was modified by this review.

## Proposed implementation scope

The exact implementation origins to be freshly checked and exhaustively audited are:

- `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry`;
- `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView`;
- `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract`.

The original `Paper.lean` remains unchanged and is not included in this compiler-acceptance claim. The new original-contract consumer imports `NativeView`, the original selected relative datum, and `ContinuationEnergy` directly. Its K/H expressions are definitionally the same bodies as the reference `Paper.lean` wrappers. This avoids importing the optional puncture-removal adapter without removing any hypothesis or conclusion of the current attachment action. No fresh compilation of `Paper.lean`, its filled-profile wrappers or the puncture-removal dependency chain is claimed.

## Exact original action

The baseline action states:

> Let r be the literal reassembly from the edge-first cylindrical ambient to ℂ×(Dart E→UnitSphere), and let L be the inverse image under r of imageCylinderLabel for the retained Hamiltonian image P'. For every planar profile γ, cobordismFixedBoundaryLower γ (compactSupport edge P') is contained in L. Thus each retained K or H_tau solution has its same compactified map as a square with the fixed coefficient labels L and the original upper support.

Its original assumptions require the selected comparison problems and retained data of `continuation-analysis--end-window-passage`, the literal map

`r((z,p_edge),p_remaining) = (z,assemble edge (p_edge,p_remaining))`,

the unchanged moving analytic boundary condition, equation, weight and physical map, and coverage of both comparison directions, every relative-homotopy track, and their limit profiles.

The attachment is a geometric statement about every supplied original solution. It does not construct an admissible or regular relative homotopy family. A proof for an arbitrary retained family is appropriate here; claiming construction of that family would not be.

## Prerequisite snapshot

The exact baseline node has these four prerequisites, in this order:

| Prerequisite | Baseline status | Meaning |
| --- | --- | --- |
| `continuation-data` | `proved` | Construct the admissible continuation family |
| `continuation-analysis--parameter-data` | `open` | Construct the relative continuation homotopies |
| `lower-cylinder-weight` | `proved` | One character on the lower cylinder |
| `cylindrical-test-curves--selected-comparison-endpoints` | `proved` | Join the selected cylindrical datum by the comparison families |

This contribution must preserve the original statement, assumptions and these prerequisites. Closing the attachment does not close the open relative-family construction. No new auxiliary parameter, datum, chord pair, or coefficient evaluation may be selected to make the attachment hold.

## Manuscript correspondence

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.

1. In the proof of `prop:cone`, the paragraph beginning “For the moving lower boundary” fixes an ambient cocycle pulled back from the compact factor, evaluates the lower side using the fixed primitive on the same Hamiltonian image `P'`, and keeps the upper primitive on `V`. It explicitly assigns the one lower coefficient label `ℂ × P'` throughout the isotopy.
2. In the graph-weight construction, the paragraph beginning “For the fixed transverse image” defines the pair map by the inverse of that same Hamiltonian image, obtains the lower relative lift by pullback, and explicitly permits its coefficient subset even though that subset is not Lagrangian. Every moving test boundary lies in it. The same labelled evaluation is then used throughout the comparison.
3. In the signed-square construction in §3, the two oriented triangles, signed lower and upper sides, and the full parametrized asymptotic ends define the open integral class. The inherited implementation uses this same orientation and does not collapse nonconstant chord paths to endpoint points.

The inherited proof matches these passages. No mathematical discrepancy requiring a manuscript edit was found.

## Source-level verification of inherited implementations

### Geometry

`originalCylinderAssembly_readback` reads the exact installed assembly; it preserves the planar point and places both edge sphere factors and all remaining dart factors in their original positions. `movingCoefficientHeightImage` is the original time-one Hamiltonian homeomorphism. The equation `originalMovedLower_eq_coefficientHeightImage` identifies its image with the actual retained moved support.

`movingCoefficientLower` is an abbreviation of the existing `commonLowerLabel`. `movingCoefficientLower_eq_preimage` identifies it with the requested pullback of `imageCylinderLabel`. No new relative lift or normalization is chosen.

`physicalProfile_subset_movingCoefficientLower` handles an arbitrary real planar profile and uses only the unchanged compact factor of the physical lower support. It has no bounded-window, smooth-profile, energy, or small-parameter premise. The selected, baseline and relative-track consumers therefore cover both directions and every supplied neck. `commonLabels_eq_nativeSupports` identifies the preexisting upper label with the original upper brane support; it does not enlarge that support.

### Native square and installed class

`coefficientView` receives an actual continuation strip with its original varying analytic lower track. It copies `map`, `atOutput`, `atInput`, `atUpper`, `smooth`, `equation` and `finiteEnergy` literally. Only `atLower` is read through the proved set inclusion. The original analytic solution remains available as the input; no analytic existence statement is inferred from this coefficient-only view.

`coefficientView_nativeReadback` retains both full chord paths and the physical density. `coefficientView_class_readback` gives the original signed-square class with the correct lower/upper signs. `installedMovingCoefficientClass` changes only the presentation of the fixed labels by the proved equality `commonLabels_eq_nativeSupports`; its readback returns the same square class. This equality transport neither changes the square nor chooses another cocycle.

### Actual retained K and H data

`retainedK_coefficientView` and `retainedK_coefficientClass` use the caller's exact selected comparison family and its supplied member `c`. `retainedH_coefficientView` and `retainedH_coefficientClass` use the actual `selectedData` built from the same two comparison families, their same retained members `bfirst` and `bsecond`, the supplied finite neck `T`, and the supplied relative parameter `c`. Both directions remain explicit. All complete input and output paths appear unchanged in their types.

These are universal attachment consumers, not assertions that the separate admissible/regular relative-family action has been completed.

### Limit profiles

`isClosed_movingCoefficientLower` proves closedness of the fixed lower coefficient label by the closed image under the same homeomorphism and continuous original full projection. `nativeLowerTrace_limit_mem` consequently applies to arbitrary convergent physical lower-trace values on the original nontrivial filter, with no new subsequence.

As a reviewed reference, the two existing `retained*_filled_coefficientTraces` theorems use the actual filled map in `NativePunctureRemovalOutcome`; they preserve its original lower track and unchanged upper trace. They do not reconstruct the filled map, remove punctures again, or assume the energy of an unconstructed limit. These optional wrappers are not in the fresh-check scope. The new original-contract consumer independently exposes both fixed-label limit clauses using the existing properness/closedness of the original upper brane and arbitrary-filter physical trace convergence.

## Source-level verification of OriginalContract.lean

The complete new file was independently reviewed at SHA256 `59e530a363291fa0e7e70e09bc2bfb16606985835fa09c41f3e6eba7d7e58bc8`. Its twelve source-declared public heads consist of two definitions and ten theorems. All pass source-level mathematical and original-contract review, subject to fresh compilation and exhaustive audit. The reviewer compared the earlier `Paper`-importing version with the present file and checked that the only mathematical expression substitutions expand the literal definitions of the preexisting K/H view and class wrappers. Every data parameter and conclusion remains unchanged.

`coefficientView_energy` retains the literal integral, whose integrand and domain are unchanged. `coefficientView_originalLowerTrace` confirms that the coefficient view still satisfies the original varying analytic boundary at every compactified source point, including the corners. The latter is a consequence of the unchanged map; it is not a new analytic existence argument.

`profileCoefficientView` and `profileCoefficientClass` accept an arbitrary source-dependent family of planar profiles. Their readbacks preserve the same original compactified map, both full ordered end paths, the physical lower membership and its coefficient-label membership together, the unchanged upper trace, the density and energy, and the original signed-square class in the installed module. There is no smoothness, bounded-profile, confinement, or neck-length condition on the coefficient inclusion.

`physicalBoundaryLimits_coefficientTraces` makes the two-sided limit attachment explicit on the caller's original nontrivial filter. The lower label is closed by the inherited image/projection proof. The upper support is literally the range of the original upper brane embedding, which is closed because `upperBrane_isProperMap` supplies properness. The pointwise convergence and physical trace hypotheses concern the actual approximating maps; no new extraction, convergence rate or geometric compactness premise is introduced. This is a label-preservation theorem for supplied convergent profiles, not a producer of convergence.

`endpointStripCoefficientView_readback` retains an actual autonomous end profile and its full chord paths and energy. The energy comparison is definitionally justified by `ContinuationData.ofStripData`, `Strip.toContinuation`, `stripDensity` and `continuationDensity`: the datum has no added longitudinal dependence, and the physical map and original integral domain are unchanged.

`retainedK_originalReadback` and `retainedK_originalClass` consume `Kfirst.family.data c` with the original selected moving track and complete end paths. `retainedH_originalReadback` and `retainedH_originalClass` consume the literal `selectedData hQ W Kfirst Ksecond bfirst bsecond T c`. They retain both selected K families, their members, the original neck and relative parameter, the moving analytic track, original upper support, density, energy, and signed physical square. Both directions and every supplied finite real neck are covered. No new regularity, positivity-of-neck, small-region, or class-equality premise is assumed.

The local `KView` notation is precisely `movingStripCoefficientView` at `A := Kfirst.family.data c`; the local `HView` notation is precisely `relativeStripCoefficientView` at `A := selectedData hQ W Kfirst Ksecond bfirst bsecond T c`. Each class expression is the existing `installedMovingCoefficientClass` applied to that exact view. These are the full defining bodies of the corresponding `Paper.lean` wrappers, not replacements of the selected objects.

The new consumer file does not alter any of the three inherited implementation files. It supplies explicit original-contract readbacks and the missing two-sided public limit consumer without changing the action's mathematical scope.

## Compatibility with existing downstream consumers

`JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/Class.lean`, theorem `autonomousCoefficientClass_eq_movingClassMap`, proves that the coefficient view of an original autonomous strip is its class under the installed moving-to-common label map. It keeps the same square and full endpoint paths. This confirms compatibility with the endpoint matrix-weight normalization.

`JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean`, theorem `original_selected_moving_full_readback`, already reads back the literal retained K map, its full ends and density. `original_selected_moving_indexOne_fibre` uses the installed `retainedK_coefficientClass`; no independent class is substituted.

No downstream source needs to be overwritten for this attachment.

## Independent audit-design review

The root-authored `Audit.lean` was inspected completely at SHA256 `9be5b32cb5012c37be4a45549dc8821e8ffa99da02300d5deeee9d3c9c4e324a`. The companion `audit-expected-heads.json` was reviewed at SHA256 `f26e48d3d981af315dd84b0c31bf0fe72e4601de267b36b24509dd758809df98`.

An independent source scan compared all source-declared `def`, `abbrev` and `theorem` heads from the three implementation files with both the audit's required array and the JSON inventory. The three ordered inventories agree exactly: 34 unique required public declarations, comprising 25 theorems and nine definitions. Thus the intended public inventory omits no such source-declared head in these files. Runtime-generated and private declarations are handled separately by the exhaustive environment traversal.

The audit requires exactly the three stated implementation origins. Each must appear as a direct public import and a direct import-all. The inventory rejects duplicate owners and required names, absent or private required heads, incorrect actual owners, and incorrect declaration kinds. It also rejects a directly imported moving-label implementation omitted from the owner inventory.

For every required public head, the audit checks that its elaborated type is closed and records its level parameters, type fingerprint and readable type with deep terms, proof terms and binder types enabled. Each of the nine critical definitions additionally has its complete closed body rendered under the same options. The audit rejects the explicit omission marker `⋯`. The bodies expose the retained height image, lower label, generic coefficient view, selected/relative/endpoint views, installed class, and both all-profile definitions.

Independently of the required-public list, every constant whose actual defining module is one of the three owners is traversed, including private and compiler-generated declarations. The code records each declaration's type, kind, privacy/export flags, owner and recursive axiom dependencies. It rejects every recursive axiom except `propext`, `Classical.choice` and `Quot.sound`, and rejects open elaborated types. Per-origin and total counts are emitted. Nonempty origin inventories and duplicate-count checks prevent vacuous origin acceptance.

This is a sound design for the intended source scope. Source inspection is not evidence that the audit executed successfully. The runtime transcript, actual counts, complete rendered output and source/import/configuration bindings remain to be independently reviewed after fresh compilation. The noncryptographic Lean expression fingerprints are auxiliary diagnostics; external source and output SHA256 bindings must supply artifact identity.

## Boundaries of acceptance

The reviewed attachment does not establish class conservation in a limiting building, excision, class addition along coherent collars, multiplicativity of a complete boundary count, a new analytic boundary condition, regularity, compactification, or existence of a relative continuation family. Those remain the responsibility of their existing actions and owners.

In particular, the preexisting finite-energy field is retained from a supplied solution. It is not a new finite-energy theorem for unknown completed zeros.

## Exact source fingerprints at this checkpoint

| File | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Geometry.lean` | `8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean` | `f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Paper.lean` (reviewed reference only) | `0de76bf5af6ee2bc766d9a1baf01b2301914489ad052a5852a70dd806753e1ca` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/OriginalContract.lean` | `59e530a363291fa0e7e70e09bc2bfb16606985835fa09c41f3e6eba7d7e58bc8` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Audit.lean` | `9be5b32cb5012c37be4a45549dc8821e8ffa99da02300d5deeee9d3c9c4e324a` |
| `docs/validation/continuation-moving-labels-b376/audit-expected-heads.json` | `f26e48d3d981af315dd84b0c31bf0fe72e4601de267b36b24509dd758809df98` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |

## Pending review steps

- Independently inspect fresh compiler commands, source/configuration/import/output bindings, complete audit transcript and exact-source receipts. Cached ancestors and partially successful dependency builds are not fresh-root acceptance.
- Review the final target-only diff and any blueprint update against the original statement, assumptions, prerequisites and frozen layout.
