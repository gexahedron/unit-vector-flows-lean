# Independent analytic/reference transcript preparation — 9 December 2026

Reviewer: `/root/independent_phase_transcript`, a fresh non-author of every implementation and build/evidence helper reviewed here.

**Status: source-expectation preparation only. No actual successful full compiler transcript, complete fresh receipt set or original artifact has been reviewed by this agent. No runtime or full-action acceptance is granted.**

## Exact source and disjoint review scope

The parent assigned exactly these nine implementation owners of `continuation-maps--breaking-phase-slice`: ComponentTest, DualContinuity, LinearSlice, PhysicalPullback, ReferenceComponentTest, CompactReference, MovingReference, ReferencePhase and NativePhaseContinuity. Other owners and the final all-nine-paper-case contract remain with the complementary reviewer.

I fetched and read the complete source files from integration `36152f9966cc77f7e13be7c58d9f74af4312dcac`. I independently checked that these same nine blobs occur in working primary `0c070b3b27c54d20a9cc7100c03f48070f520959`, tree `22d3e93776d3d261b0755ffbbe5408acee9a7c7e`. This memo is added to that primary source checkpoint; it does not merge the separately owned predecessor.

| Source | Git blob | Independently recomputed SHA256 |
| --- | --- | --- |
| ComponentTest.lean | `e2517199b9e10a8ad08f5a7896252c96bef1fb63` | `44c4f8c1049009d36251c0111e857a27bc68a9d23f8af98529ba77b3bfefdb11` |
| DualContinuity.lean | `678a040965cf84b1b6fc93ea8604eade0cbdc1ff` | `62bc357b43d7e26e23769d31f4204fbb33c413f759a040a3d866e0dd1bc8abed` |
| LinearSlice.lean | `fb7ce00a9866e6707f35fdae609e114c7e090f8f` | `9ea25ff0d85676c5cf8eda0bdfd602903787bcca757f27d6dc938951e0f6260f` |
| PhysicalPullback.lean | `0b3a975815ce1f6f50c06df608ef40eee4ca76d8` | `aa9cf176bc4e421dadf8bcc6d40430608d83f12416a2ce6ab94f7660b0a4c369` |
| ReferenceComponentTest.lean | `d169343c960604bb210a44c99ad09bcb90b1a8a6` | `31583aa18e7f990ec65b68964a13ab6c8a77516d4f95838825add7d15e3b69ea` |
| CompactReference.lean | `89ca856de32a1f6686d4330fccd8c45e1517bd98` | `fbc820ec910303809fb2435abaeaef9b6bcd295dfcef8ff7427ee4c048eeccb6` |
| MovingReference.lean | `327bd94f33f9b15c40be157918aaac6bfc3f668e` | `f13bd518e05ddd88a3b9bff442b1a7f39c5ade89bafd0131e03202107d1c4fde` |
| ReferencePhase.lean | `ff6991a991a512a87ba6aa12d525920748017118` | `4a1f6ec3191c16a1f3fbb1423aa3f18f0d74de40969dea4bc86dac4a2cd97221` |
| NativePhaseContinuity.lean | `fa200490372a93b546886fbad389beb22112b6da` | `1b9f1ab7c529765786d2eabbc7680ceeb089df7d3615e6e6e06de357dacbdb24` |

The immutable integration inventory is `blueprint/evidence/continuation-physical-phase-20261209-0b33/integration-main-0909d32d-generic/inventory.json`, blob `033f844b2d64f5a3bc7d5488bf4fce7ac687d955`, SHA256 `fc9be8f7e45435ac93bf875200239cc12a770a221cf086f164ca5e712e44f338`. The phase contract document is blob `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa`, SHA256 `2f7e31e39fb8dcf87d1c1f9f65de87ddf98d3e522dfaa3073fc781694b7fe1c9`.

Source digests were calculated from the exact fetched UTF-8 contents, preserving all trailing newlines. The read-only JavaScript hashing calculation was checked against the standard empty-string and abc SHA256 vectors. Its repaired-source digests also match the independently recorded earlier bindings.

## Expected actual transcript census

The assigned scope is the exact ordered restriction of the immutable public-head inventory: **58 public heads, comprising 51 theorems, five definitions, one inductive and one constructor**. The five definition bodies must be expanded in full. All actual-origin declarations, including generated/private/anonymous-instance declarations from these owners, must receive the exhaustive recursive axiom check. Their actual counts must be taken from the genuine transcript, not guessed from this source inventory.

| Owner | Public heads | Theorems | Definitions | Inductives | Constructors |
| --- | ---: | ---: | ---: | ---: | ---: |
| ComponentTest | 2 | 2 | 0 | 0 | function Object() { [native code] } |
| DualContinuity | 4 | 4 | 0 | 0 | function Object() { [native code] } |
| LinearSlice | 8 | 8 | 0 | 0 | function Object() { [native code] } |
| PhysicalPullback | 4 | 4 | 0 | 0 | function Object() { [native code] } |
| ReferenceComponentTest | 13 | 11 | 2 | 0 | function Object() { [native code] } |
| CompactReference | 4 | 4 | 0 | 0 | function Object() { [native code] } |
| MovingReference | 4 | 4 | 0 | 0 | function Object() { [native code] } |
| ReferencePhase | 17 | 12 | 3 | 1 | 1 |
| NativePhaseContinuity | 2 | 2 | 0 | 0 | function Object() { [native code] } |

The generic normalization theorem `exists_normalized_componentPhaseTest` occurs at the end of the complete required inventory, rather than beside the other ComponentTest head. This ordered restriction includes it; a contiguous owner-range extraction would be insufficient.

## Mathematical expectations to compare with actual elaborated types

### Normalization and intrinsic physical covector

ComponentTest first separates the true nonzero derivative value by a continuous real covector, chooses a smooth nonnegative compact interior cutoff, and divides by its strictly positive integral. Its generic normalization helper needs a nonzero point of a smooth field and an open interior domain. The native helper takes the actual `u.Nonstationary`, an actual frame equivalence along that strip and smoothness of its longitudinal derivative reading. It does not assume a translation vector already belongs to the weighted source, a Fredholm index, regularity or a correction.

ReferenceComponentTest derives the needed frame-reading smoothness from the supplied spatial tube and smooth embedding. Its component window is bounded in the longitudinal direction and lies strictly between the two strip boundaries. The normalized field is the actual `mfderiv` of `stripMap u.map` in direction `(1, 0)`, read by that same tube frame. The intrinsic cotangent-section statement uses the full model parameter, is smooth on the open strip and has support inside the selected compact window. The finite-dimensional assumptions concern the physical model/ambient fibres, not the weighted Sobolev source.

CompactReference and MovingReference keep the supplied negative or positive retained family. They first choose a nonzero derivative point/window, then one reference neck at least the original threshold and large enough for the plateau. The augmented chart uses exactly `T.coefficients.radius`. Its graph is the augmented tube of the literal retained reference frame. The normalized physical test and chart are chosen before the universal later-neck centre comparison.

Both end signs are explicit. MovingReference retains the full planar factor, two trace-sphere factors and every dart coordinate, with arbitrary original `forward : Bool`. Negative-end coordinates are the subtraction shift by the reference neck; the positive end has the corresponding positive physical shift. No family, endpoint path, source norm or radius is replaced.

### Literal source, scalar right inverse and codimension

LinearSlice proves positivity on an actual compact interior state in the original `StripW1p δ planes 4`, for arbitrary original trace planes and the original nonnegative weight. Its right inverse has type `ℝ →L[ℝ] StripW1p δ planes 4` and is a right inverse only of the scalar phase functional. Surjectivity then gives the closed kernel and a one-dimensional quotient of that same source.

The inverse-twist corollaries write the exact upstream source-functional convention with `Θ.symm.toContinuousLinearEquiv`. No new source functional, Floer-derivative inverse, translation-kernel dimension or bound uniform in the neck is asserted. Generic completeness assumptions on the model fibre are retained where the existing source/gauge API requires them.

### Fixed chart, open physical domain and whole-region pullback

PhysicalPullback explicitly retains `hsource` and `hgraph` in all four public APIs. The source certificate is the original full-radius product `openStrip ×ˢ ball 0 S.radius`; the graph certificate identifies the very same partial diffeomorphism with `augmentedTube S`. These already supplied chart certificates must remain visible in the elaborated types.

The central pullback theorem quantifies over every `x ∈ T.region`, not a smaller radius or a selected correction. Its only comparison premises are the exact radius equality and whole-ball plateau identity for the supplied fibre isometry. The proof uses the original region-to-ball value bound, the actual chart inverse law and the strip-shift integral identity. It concludes both membership in the fixed physical phase domain and literal equality with the original source functional.

OriginalReferencePhase keeps one actual reference tube, test and chart. Its centre and normalization fields refer to the same original autonomous strip. Its domain and phase are fixed before any later shift, alignment or source gauge is supplied. Its centre belongs to the open domain and has phase zero. Its covector has compact interior support and pairs to one with the actual longitudinal derivative. The source functional remains a functional on the original weighted trace source.

### Continuity through the supplied gauge

DualContinuity proves operator-norm continuity, using translation of the compact test in conjugate exponent 4/3 and continuous-linear Lp pairing/composition. The actual growing weight is unchanged. The analytic helpers explicitly require continuity of the actual fibre equivalence or inverse twist; this is a helper premise that the final native geometric consumers must prove, not an accepted substitute for that final obligation.

NativePhaseContinuity restricts the continuity domain to the supplied neighborhood while keeping the exact gauge, source norm, weight and functional. The generic first theorem retains its existing CompleteSpace model-fibre premise; the physical-reference specialization uses its existing finite-dimensional model fibre. It does not add a new completeness assumption on the source or choose a replacement gauge.

## Five definition-body expectations

The actual transcript must expose these complete definitions, with all elaborated parameters visible:

1. `componentPhaseWindow B` is exactly `Ioo (-B) B ×ˢ Ioo 0 1`.
2. `referencePhaseCovector S q J z` is exactly the cutoff-scaled composition of `J.covector` with `(S.frame 0 (q z)).toContinuousLinearMap`.
3. `OriginalReferencePhase.domain` is the original `physicalPhaseDomain` for the same test, chart and fixed reference shift.
4. `OriginalReferencePhase.phase` is the original `physicalPhase` for those same data and the identity fibre equivalence.
5. `OriginalReferencePhase.functional` is the original test's `sourceFunctional` at the supplied original weight, shift and isometry's continuous-linear equivalence.

The complete `OriginalReferencePhase` and `.mk` types must also expose the actual centre, full-radius chart, true-derivative normalization and intrinsic smoothness fields. Reviewing the five abbreviated descriptions above is not a substitute for reading those actual elaborated strings.

## Paper correspondence and limits

I independently read the phase-construction passage in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`, SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

The bounded source construction matches that physical normalization/inverse-chart step. It instantiates the paper's allowed exponent range by the original retained source exponent 4. Compact interior support permits the integral formulations on the physical strip and the original open-strip measure to agree. The nonzero source functional is proved by compact interior states; no extra weighted-translation-vector premise is inserted. The later translation-to-slice uniqueness, derivative-kernel/Floer inverse and full continuation/Jain conclusions are outside this assigned deduction.

No manuscript mismatch was found in these nine source files. This is a source-level finding pending the actual compiler and original-artifact review.

## Exact public-head checklist

Every name below has the common prefix `JainFirst.Unconditional.ContinuationPhysicalPhase.`. These are expected rows only, not reported compiler observations.

### ComponentTest

- `exists_normalized_physical_component_test` — theorem.
- `exists_normalized_componentPhaseTest` — theorem.

### DualContinuity

- `continuous_scalarRawRead_covector` — theorem.
- `continuous_ambientFunctional_variableFrame` — theorem.
- `continuous_pulled_sourceFunctional_variableFrame` — theorem.
- `continuous_pulled_literalPhaseFunctional_variableTwist` — theorem.

### LinearSlice

- `exists_sourceFunctional_positive` — theorem.
- `exists_sourceFunctional_rightInverse` — theorem.
- `sourceFunctional_surjective` — theorem.
- `sourceFunctional_ne_zero` — theorem.
- `sourceFunctional_closed_codim_one` — theorem.
- `literalPhaseFunctional_nonzero_surjective` — theorem.
- `exists_literalPhaseFunctional_rightInverse` — theorem.
- `literalPhaseFunctional_closed_codim_one` — theorem.

### PhysicalPullback

- `reference_centre_in_phaseDomain` — theorem.
- `reference_physicalPhase_at_centre` — theorem.
- `reference_physicalPhase_continuous_near_centre` — theorem.
- `physicalPhase_pullback_of_reference_tube` — theorem.

### ReferenceComponentTest

- `componentPhaseWindow` — definition.
- `isOpen_componentPhaseWindow` — theorem.
- `componentPhaseWindow_subset_openStrip` — theorem.
- `componentPhaseWindow_negative_plateau` — theorem.
- `componentPhaseWindow_positive_plateau` — theorem.
- `exists_nonstationary_component_phase_window` — theorem.
- `exists_normalized_shifted_reference_component_test` — theorem.
- `referencePhaseCovector` — definition.
- `referencePhaseCovector_apply` — theorem.
- `tsupport_referencePhaseCovector_subset` — theorem.
- `hasCompactSupport_referencePhaseCovector` — theorem.
- `contMDiffOn_referencePhaseCovector` — theorem.
- `exists_smooth_normalized_shifted_reference_component_test` — theorem.

### CompactReference

- `negative_compact_reference_centre` — theorem.
- `exists_negative_compact_physical_reference` — theorem.
- `positive_compact_reference_centre` — theorem.
- `exists_positive_compact_physical_reference` — theorem.

### MovingReference

- `negative_moving_reference_centre` — theorem.
- `exists_negative_moving_physical_reference` — theorem.
- `positive_moving_reference_centre` — theorem.
- `exists_positive_moving_physical_reference` — theorem.

### ReferencePhase

- `OriginalReferencePhase` — inductive.
- `OriginalReferencePhase.mk` — constructor.
- `OriginalReferencePhase.domain` — definition.
- `OriginalReferencePhase.phase` — definition.
- `OriginalReferencePhase.domain_open` — theorem.
- `OriginalReferencePhase.phase_continuous` — theorem.
- `OriginalReferencePhase.centre_tube` — theorem.
- `OriginalReferencePhase.centre_mem` — theorem.
- `OriginalReferencePhase.phase_zero` — theorem.
- `OriginalReferencePhase.covector_compact_interior` — theorem.
- `OriginalReferencePhase.covector_normalized` — theorem.
- `OriginalReferencePhase.functional` — definition.
- `OriginalReferencePhase.functional_nonzero` — theorem.
- `OriginalReferencePhase.functional_surjective` — theorem.
- `OriginalReferencePhase.kernel_closed_codim_one` — theorem.
- `OriginalReferencePhase.pullback` — theorem.
- `OriginalReferencePhase.continuous_pulled_functional` — theorem.

### NativePhaseContinuity

- `continuousOn_pulled_sourceFunctional_variableFrame` — theorem.
- `OriginalReferencePhase.continuousOn_pulled_functional` — theorem.

## Remaining evidence and review gate

Before this memo can become an actual transcript acceptance report, obtain the genuine successful producer's independently verified complete audit stream, exact source bindings and complete fresh receipts/outputs. Require every stream chunk and final marker; independently bind the full audit bytes and the source hashes. Then read all 58 complete public type strings and all five complete definition bodies, check each actual owner/kind/export/private flag and every assigned actual-origin axiom row, and reconcile owner/total counts with the global audit.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed recursively. Source-only expectations, previous incremental successes and this memo do not promote the fresh accepted-root total or the phase action. The original node remains Open while its listed equation-continuity prerequisite remains Open. This reviewer does not edit proof/build source, start CI, publish a blocked peer archive or merge the predecessor.
