# Native local fullness for the same coherent gluing

## Verification record — pending

This is a mathematical scope record. It is not a compiler receipt until the final acceptance fields below are filled and the independent artifact checks pass.

- Accepted immutable source: **PENDING_ACCEPTED_SOURCE_SHA**.
- Strict hosted run: **PENDING_ACCEPTED_RUN_URL**.
- Independent acceptance receipt: **PENDING_ACCEPTANCE_RECEIPT**.
- Actual originating declarations, including private and generated declarations: **PENDING_DECLARATION_COUNT**.
- Recursive axiom inventory: **PENDING_AXIOM_INVENTORY**.

The acceptance boundary is ten freshly checked strict Lean roots, nine implementation origins, and 28 required public heads: 25 theorems and three definitions. The allowed recursive axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`. Compiler success and artifact acceptance are recorded separately. The complete receipt binds the provider metadata, original ZIP, exact source and helper commits, package and compiler configuration, project import closure, commands, receipts, output parts, and every bounded memory retry.

## Implementation and audit scope

| Root under `JainFirst/` | Required public heads |
| --- | ---: |
| `Analysis/NativeCurveLocalFullness.lean` | 4 theorems |
| `Native/StripChartIndexTwoRealCoordinate.lean` | 3 theorems |
| `Pairwise/NativeCoherentGluingLocalFullnessTrine.lean` | 5 theorems, 1 definition |
| `Pairwise/NativeCoherentGluingLocalFullnessStage.lean` | 3 theorems, 1 definition |
| `Native/StripChartKernelBoundRealCoordinate.lean` | 4 theorems |
| `Pairwise/NativeBaseStageLocalFullnessKernel.lean` | 1 theorem |
| `Pairwise/NativeBaseStageLocalFullnessProduct.lean` | 1 theorem |
| `Pairwise/NativeCoherentGluingLocalFullnessBase.lean` | 1 theorem |
| `Pairwise/NativeCoherentGluingLocalFullnessAllStages.lean` | 3 theorems, 1 definition |
| `Pairwise/NativeCoherentGluingLocalFullnessAudit.lean` | Executable exhaustive audit |

The [audit](../../JainFirst/Pairwise/NativeCoherentGluingLocalFullnessAudit.lean) checks the actual defining module, public visibility, and declaration kind of every required head. It also enumerates every declaration originating in the nine implementation modules, including private and generated declarations, and recursively checks their axioms. An imported substitute cannot satisfy an expected owner.

## The theorem chain

The [topological engine](../../JainFirst/Analysis/NativeCurveLocalFullness.lean) proves that a continuous injective curve from an open subset of the real line has neighborhood image at any point admitting an actual real coordinate in the target. Restrict to a compact interval within that coordinate neighborhood, use strict monotonicity and the intermediate value theorem, and transfer the resulting interval back through the coordinate. No global separation or manifold premise is imposed on the whole target.

The [native index-two bridge](../../JainFirst/Native/StripChartIndexTwoRealCoordinate.lean) starts with one actual `StripChart.Realized`. Full index two gives sliced index one for its literal translation slice. Surjectivity makes the sliced kernel one-dimensional, and the Banach implicit-function theorem gives a real coordinate on that literal sliced equation. Composing with the same chart’s quotient homeomorphism gives the real coordinate in the original native translation quotient.

This argument requires the index to belong to the section used by the quotient chart. An index-two statement about an independently chosen section is insufficient. The trine, proper-stage, and base-stage adapters establish that attachment in their respective original constructions.

## Trine: original class addition retains the spatial witness

The terminal [trine consumer](../../JainFirst/Pairwise/NativeCoherentGluingLocalFullnessTrine.lean) is `TrineCoherentCorrectionFamily.localFullness_of_originalPacket_pairClass`. It consumes the original packet, its original before-datum cap inequality, and the integral class-addition statement for the very same recovered strip. The existing `exists_trineHeight_family_uniform_gluingNativeIndex` theorem then constructs the precise spatial index-two witness. Its spatial tube supplies the quotient chart, and restriction preserves its full derivative and index.

The cap is literally `Classical.choose (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)`. The proof that the original weight lies below it must be retained from the original selection. No fresh datum, smaller weight, replacement cap, correction, regional zero, recovery, inverse family, or frame family is chosen.

The supplied `C`, original source family `A`, physical phase choices, regional zero, compactified map, rate, weight, and full outer chords remain fixed. The named recovery `C.nativeStrip` is definitionally the native strip of `C.regionalZero`; the proof does not identify two independently selected zeros.

An erased `TrineNativeFullIndexTwo` output asserts an index-two realized full section but forgets the spatial transport needed by this quotient construction. The local-fullness node therefore uses coherent class addition directly, together with the original packet and cap, to construct the required spatial witness. This is the reason for the single incoming-edge correction. The recovered-index action and its collar consumer remain separately recorded.

## Ordinary stages: the complete carrier

The [proper-stage adapter](../../JainFirst/Pairwise/NativeCoherentGluingLocalFullnessStage.lean) covers stages `s ≠ ∅`. Its quotient coverage retains the exact equality `c.toStripSectionChart = selectedSection.chart.restrict N`. Consequently, the selected full derivative’s index belongs to the literal quotient chart. The real-coordinate argument applies to the same recovered strip at the same weight.

The [all-stage adapter](../../JainFirst/Pairwise/NativeCoherentGluingLocalFullnessAllStages.lean) covers the entire sum `AllStageBrokenConfigurations`, including the empty base stage. A fixed original `Qbase` family is supplied before the carrier member and neck parameter vary. Its `stageRecoveredFullIndexTwo` predicate matches the actual sum: the proper branch uses the exact selected-section derivative at the literal recovery, and the base branch uses the exact retained product derivative at its retained center.

The subsequently published [coherent producer projection](../../JainFirst/Unconditional/StageCoherentCorrections/General.lean) supplies `K.toGeneral`, definitionally the same `K.family`. The all-stage consumer applies with `C := K.toGeneral`. Its original source threshold and phase slices remain the parameters of `K`; the threshold, inverses, corrections, pair restrictions and native recovery are unchanged. This attachment introduces no geometric selection or additional premise. The producer's carried-coordinate continuity does not by itself discharge the separate physical-map continuity, nonstationarity, quotient injectivity or retained-index inputs.

The final theorem `stageCorrection_allStages_localFullness` states that every neighborhood of an interior neck parameter has neighborhood image in the original native quotient. `stageCorrection_allStages_isOpenEmbedding` gives the companion open embedding of the same curve. Both refer to the same `C.nativeStrip` and the same later open ray.

The continuity premise is continuity of the literal compactified strip maps `(C.nativeStrip ...).map`. A private audited lemma derives native quotient continuity through the induced strip topology, the nonstationary subtype, and the continuous quotient projection. A stronger, separately assumed quotient-continuity result is not required.

The original base-model cap is retained explicitly. `selectedWeightOrder_with_originalPacket_baseModels` selects it before the datum and weight. The stronger `selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices` retains that cap, packet, and the exact `retainedBaseProductChoice` family with its relative-index evidence. The final consumer invokes neither selector again and does not infer a base cap from `StageWeight` alone.

## Base stage: attach the original product index to the actual physical kernel

The base index belongs to an original normalized product section `Q`, at its retained center, while the native quotient is constructed from a completed physical section `C` of the same strip. The existing bare coverage conclusion supplies an existential realized quotient chart and target membership; it does not retain the equality identifying its full section with the completed physical section used in the construction. The new base adapter retains that equality. Onto transfer alone cannot identify the original product index with the full physical index.

The proof uses the reverse physical-core derivative and weighted-value transport from the original ordinary-stage sliced inverse. It constructs an injection between actual kernels, without asserting invariance between arbitrary charts.

1. **Keep the moving indices attached to the original product.** For every nonstationary local factor of the fixed `Q`, `Q.moving_nativeIndex_of_pairAcceptance` supplies a realized spatial comparison chart and an explicit equality with the index of that exact factor of `Q`. The original packet supplies surjectivity.
2. **Eliminate stationary readouts.** The genuine constant comparison model stays at the original positive weight. A directional map to weight zero, together with the dense derivative and weighted-value identities and the unweighted inverse, proves that a stationary readout of a physical-kernel element vanishes. This internal use of weight zero changes no analysis weight, gluing correction, or retained product. Weighted stationary invertibility of the auxiliary comparison model is not asserted.
3. **Inject the physical kernel into every moving factor kernel.** The [finite-active kernel theorem](../../JainFirst/Pairwise/NativeBaseStageLocalFullnessKernel.lean) constructs a linear injection from the actual physical kernel into the product of active comparison kernels. It handles any finite active subset, including an empty one. The derivative/value identities and injective weighted-value map establish the comparison.
4. **Read the bound from the retained product.** The [product theorem](../../JainFirst/Pairwise/NativeBaseStageLocalFullnessProduct.lean) identifies each active comparison index with its factor of `Q`. The stationary factors of that same `Q` already have index zero. Fredholmness and surjectivity turn the active indices into finite kernel dimensions. Their sum is the original full product index, so product index two bounds the actual physical kernel by two.

Writing `Dphys` for the actual physical derivative and `Dv` for the moving comparison derivatives, the conclusion is

$$
\ker D_{\mathrm{phys}}\hookrightarrow\prod_{v\,\mathrm{moving}}\ker D_v,\qquad
\dim\ker D_{\mathrm{phys}}\leq\sum_{v\,\mathrm{moving}}\operatorname{ind}D_v
=\operatorname{ind}D_Q=2.
$$

The [base quotient theorem](../../JainFirst/Pairwise/NativeCoherentGluingLocalFullnessBase.lean) constructs native quotient coordinates while retaining `c.toStripSectionChart = C.chart.restrict N` and membership of zero in that region. Original-packet end jets, the original base cap, and actual physical-section regularity provide the realized chart. The kernel bound therefore belongs to its literal full derivative.

The [kernel-bound coordinate theorem](../../JainFirst/Native/StripChartKernelBoundRealCoordinate.lean) supplies the lower bound. The actual normalized translation vector lies in the full kernel and has phase value one, so it is nonzero. Full Fredholmness supplies finite dimension. Full surjectivity identifies the index with this positive kernel dimension, which is at most two.

Index one would make the actual quotient point isolated by the zero-dimensional level-set theorem on its literal translation slice. A continuous injective curve from an open real ray cannot hit an isolated target point: the inverse image of that open singleton would be an open singleton in the ray. Thus the index is two, and the real-coordinate theorem applies.

Every kernel dimension in this argument is the dimension of a genuinely finite-dimensional kernel. The active factors are Fredholm, and the physical section and realized quotient supply full and sliced Fredholm proofs. The argument does not use the numerical `finrank = 0` convention for an infinite-dimensional space.

## Neck thresholds and the exact local conclusion

The quotient curve is defined on `Ioi N`. For every interior neck `ell` and neighborhood `V` of it, the conclusion is `q '' V ∈ 𝓝 (q ell)`. For the blueprint’s open interval `J ⊂ (N,∞)`, take `V = Subtype.val ⁻¹' J`; its image is the requested set of native quotient classes.

The supplied ray must lie past the relevant injectivity, class/index, and nonstationarity thresholds. Taking a maximum restricts the same family and preserves injectivity. A finite maximum provides a common threshold across the complete carrier when needed. The theorem claims no fullness at the finite endpoint.

## Blueprint consequences

After exact expanded acceptance, the two local-fullness actions are Conditional on their remaining exact upstream inputs. Their local analytic and topological implications are proved; the coherent inputs remain explicitly tracked.

- Trine: same-family native continuity, quotient injectivity, and coherent class addition. Only the local-fullness incoming edge changes: class addition replaces the erased recovered-index-two output because it supplies the actual spatial witness.
- Ordinary: same-family literal-map continuity, quotient injectivity, and the original recovered proper/base index-two contract. All six dependency edges stay unchanged. Already formalized isolated index one and proper/base native coverage remain linked.

At publication, inputs independently completed by parallel work are removed from the Conditional list. This does not change the theorem’s material hypotheses or replace any original witness. The recovered-index actions, collar consumers, other agents’ claims, node positions, and all unrelated edge paths are preserved.

## Paper correspondence and limits

The [manuscript](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), especially its physical phase construction, isolated-orbit criterion, product splitting, and discussion around `eq:pair-square`, motivates this step. The formal route follows full index two, removal of actual translation, an implicit real coordinate, and local openness of the continuous injective coherent neck curve. The base kernel comparison makes the original product-to-native attachment explicit.

The source review found no manuscript correction needed for this step. The index-one-to-isolated implication used here has the stronger actually constructed open quotient chart; it is not conflated with the manuscript’s forward-only isolated-orbit criterion. Correction-range uniqueness is not used as quotient injectivity.

Coverage of every sequence converging to the broken face, equivalence with full convergence, Sobolev realization, overlapping-collar coherence, compactification, and the boundary square identity remain separate obligations. This record establishes no completed global collar or unconditional Jain-conjecture theorem.

## Recovery provenance

A temporary executor loss occurred during hosted validation. The mathematical source and CI helper commits remained on GitHub. The original before-node snapshot and both final node/source-review proposals were recovered byte-for-byte, with their earlier hashes. The local verification and metadata scripts were reconstructed and independently reviewed under new explicit hashes; the acceptance and integration receipts disclose those hashes and never identify them with the lost executable versions.

Parallel work briefly added and then removed a checkpoint-export workflow on the verification branch. Authenticated Git commit records show that the resulting branch had exactly the original verifier tree. GitHub nevertheless changed the nested PR head reported even inside old run metadata. A separately reviewed provider-checker correction records those nested fields as mutable observations and authenticates historical execution against the exact run head, head-commit identity, artifact producer, immutable helper sources and both pinned runtime merge parents. The original raw provider records are preserved, and all strict compiler, source, retry and axiom checks remain in force.

