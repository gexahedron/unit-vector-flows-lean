# Compact comparisons: second simplification review

## Decision

The autonomous weight identification has a short exact adapter on the existing native carriers. The candidate compact round-trip data already exist, with qualified successful receipts, and should be used directly rather than repackaged as a new Open construction. These two findings remove duplicated construction work, but they do not discharge the actual outgoing comparison. The outgoing end has a different upper boundary support; its attachment to a common fixed pair must be charged separately.

Three obligations remain substantive: constructing the actual outgoing fixed-pair attachment, attaching endpoint regularity to the same weighted autonomous state operator, and proving the counted compact inverse-homotopy identity. Choosing all endpoint data equal, or declaring the continuation matrix triangular, does not discharge these obligations for the already selected data. The analysis below identifies a potentially useful fixed-Hamiltonian triangular argument, but also its actual extra analytical costs. It is not credited as a reduction in the selected route.

This review uses main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`, the earlier simplification source `bb021c49785c5666027b1675ad60deb9ff882394`, and their local merge `4c946db7`. No current main Open action is promoted here. The proposed compact records are additional obligations of the earlier simplification, not existing main actions.

| Proposed additional obligation | Finding | Remaining work charged |
| --- | --- | --- |
| `transverse-test-image--compact-autonomous-weights` | Exact adapter written in `CompactAutonomousWeightIdentity.lean`; its exhaustive audit is in a separate module. | Fresh compilation and independent original-contract/evidence review; no new analytic theorem. |
| `transverse-test-image--compact-retract-data` | Existing `selectedCompactRelativeData` already constructs the required identity and separated-comparison family. Use that definition and its exact theorems directly. | No separate new mathematical action. Relative regular selection and counts remain in their original analytic obligations. |
| `transverse-test-image--compact-outgoing-family-attachment` | The actual outgoing upper support is a Hamiltonian image. Existing own-flow straightening leaves that support unchanged and therefore does not supply the required ordinary-to-outgoing comparison. | A separate Open producer: the prescribed target time gauge, complete native carrier/coefficient/operator transport, resulting forward and reverse families, and compatible regular selection. |
| `transverse-test-image--compact-endpoint-regularity` | Existing ordinary regularity and a freshly constructed continuation chart are not yet identified as the same weighted state operator. | The exact same-weight operator attachment, or a proved kernel/cokernel comparison, remains. |
| `transverse-test-image--independent-weighted-retract` | Data, curvature bounds and local section formulas do not prove compactification, recovery collars or the weighted boundary count. | The actual compact inverse-homotopy identity remains. |

The revision also retains the original generic coefficient field and local factor-swap automorphisms. No fraction-field or coefficient-descent cost is introduced by this comparison work.

With this outgoing attachment explicitly charged, the corrected proposal has eleven additional records, of which eight have implementation candidates. Its conservative Open count is 180 against 172 on the audited main. Separate acceptance of all eight candidates would return that count to 172. This is not a demonstrated numerical reduction, and the broadened analytic contracts must also be assessed. These figures supersede the intermediate 171-Open hypothetical count that omitted the outgoing attachment.

## Exact autonomous weight identification

The existing theorem `Strip.toContinuation_polygonClass` in [ContinuationNativeLabelledClass.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/ContinuationNativeLabelledClass.lean) identifies the original signed labelled polygon classes literally. Consequently any *fixed original* evaluation and character have the same value before and after `Strip.toContinuation`. This needs no newly assumed scalar equality, change of labels, or independent choice of coefficient frame.

For ordinary stage endpoints, [HamiltonianImageContinuationWeights.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean) already contains `stageContinuationWeight_toContinuation`. It applies to arbitrary original `StripData`, so the protected base and final stage are included. The new `ordinary_toContinuation` exposes that exact fact in the compact comparison interface.

For a native cylindrical end, the original coefficient convention uses

\[
 -\operatorname{nativeTraceEndPolygonDegrees}
   \bigl(\operatorname{nativeTraceEndPairClassMap}(u.\mathrm{polygonClass})\bigr).
\]

The new `nativeEndContinuationExponent` and `nativeEndContinuationWeight` use precisely this expression on the actual continuation polygon class. In particular the minus sign is retained. The theorem `nativeEndContinuationWeight_quotient` identifies the result with the original matrix's `stripWeight f (-nativeTraceEndModuliEvaluation ... q)`, including the outgoing `true` end. It does not silently substitute the positive ordinary-stage exponent at that end.

The three exact block comparisons already have the required gauges in [CylindricalEndBlocks/Characters.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/CylindricalEndBlocks/Characters.lean):

- `outgoingFullModuli_weight_eq_nativeTraceEnd` uses the actual outgoing full-moduli homeomorphism and `outgoingNativeTraceEndGauge`.
- `incomingTorus_weight_eq_stageExponent` uses the original incoming torus homeomorphism and `incomingTorusGraphGauge`.
- `incomingAnti_weight_eq_stageExponent` uses the original incoming antidiagonal homeomorphism and `incomingAntiGraphGauge`.

Rewriting those existing identities by the core autonomous-weight equality gives their continuation form. Three candidate wrapper theorems are preserved, explicitly **unchecked**, in `optional-block-gauge-attachment.lean.txt` outside the Lean source tree. They are unnecessary for the compact autonomous-weight action and are not part of the fresh checked contribution or its declaration count.

The stationary theorem uses the actual stationary strip's zero polygon class. A stationary strip may trace a nonconstant Hamiltonian chord; no constancy in the time direction is assumed. The coefficient is one. This statement does not establish stationary index normalization or the identity contribution to a count.

The owned module has eight required public declarations: six theorems and the two definitions above. Its audit checks the complete origin, including private and generated declarations, and recursively permits only `propext`, `Classical.choice` and `Quot.sound`.

**Scope of the definition.** Future compact counts must use this literal evaluation, or separately prove agreement with it. An equality proved for `nativeEndContinuationWeight` does not certify an unrelated continuation-weight definition. Nor does an autonomous class equality prove the weights at every boundary of a compactified parameterized moduli space. Those are different statements.

## Existing compact inverse-family data, with exact receipts

Fix the actual ordered compact endpoints `A,B`, supplied families `Qf : CompactContinuationFamily A B` and `Qr : CompactContinuationFamily B A`, and their already selected parameters `bf,br`. The existing definition is

```lean
selectedCompactRelativeData Qf Qr bf br T c
```

It uses the original forward family's relative perturbation directions and the supplied selected round trip. It does not select new endpoints or new forward/reverse members. The following declarations in namespace `JainFirst.Pairwise.NativeRelativeContinuation` are the direct dependencies; no additional packaging record is needed.

| Required property | Existing exact declaration |
| --- | --- |
| Actual candidate datum | `selectedCompactRelativeData` |
| Literal identity at `T = 0`, for every `c` | `selectedCompactRelativeData_identity` |
| Unperturbed relative parameter | `selectedCompactRelativeData_parameter_zero` |
| Original complete autonomous tails | `selectedCompactRelativeData_ends` |
| Joint smooth Hamiltonian and structure | `selectedCompactRelativeData_jointSmooth_hamiltonian`, `selectedCompactRelativeData_jointSmooth_structure` |
| Preserved shared boundary structures | `selectedCompactRelativeData_lower_boundary`, `selectedCompactRelativeData_upper_boundary` |
| Original selected forward and reverse data on every sufficiently large translated bounded window | `selectedCompactRelativeData_forward_window`, `selectedCompactRelativeData_reverse_window` |
| Correct intermediate structure and decaying central Hamiltonian error | `selectedCompactRelativeData_middle_structure`, `selectedCompactRelativeData_middle_hamiltonian_tendsto` |

The source is [NativeRelativeContinuationCompactRelative.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean), based on [CompactSelected](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeRelativeContinuationCompactSelected.lean) and [Compact](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeRelativeContinuationCompact.lean). A finite list of required supplied pairs is handled by applying the same definition to each pair. A further simultaneous *data* selector is unnecessary. The later regular-relative-parameter selector is a separate obligation.

These are fixed-boundary families. In an outgoing comparison, the actual Hamiltonian-image support must first be transported to the required common pair with its exact endpoint, chord and coefficient identifications. The broader independent weighted-retract action must retain that attachment and construction of the actual ordered comparisons. `selectedCompactRelativeData` does not itself construct an outgoing change of boundary support or certify its counted map. In particular, the `ordinaryToSelectedIncoming` wrapper of `PaperContinuation` concerns the `false` incoming end; it is not an implicit ordinary-to-outgoing-`true` theorem.

All twelve public heads in the table are explicitly required by the existing [NativeRelativeContinuationAudit.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeRelativeContinuationAudit.lean). The original successful run is [47782169343](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47782169343), attempt 1, source `32eb0c811b2ddaf3abd924318d4231ed5cc285e0`, helper `477ada46fa84f923711f74135258ea852715062c`, workflow merge `bc1f3fcbebd84b3851021648004a75ed2f829006`, job `146503517727`. Artifact `16042669349` has SHA256 `f0c92522272253d30e746774e5e3fe8fca6d01bef6d772617b6a2322ab1729fc`.

This review compared the four current source files with the source hashes in the original successful receipts. All match exactly:

| Module suffix | Current and original-receipt SHA256 |
| --- | --- |
| `NativeRelativeContinuationCompact` | `6800503c4cb04389bbbd9b216f6f046055377725f7e8dd99728d699fa7330671` |
| `NativeRelativeContinuationCompactSelected` | `161add17b30983c1663be505a5be117a06ffab22681e5703c2a5b4a356727ae8` |
| `NativeRelativeContinuationCompactRelative` | `d7fcefcadbb63e03d2986b5d0074a438e9d5fbe34e954dce6bb15a519927844b` |
| `NativeRelativeContinuationAudit` | `fd78caac9c4b5fc25fcdf68736a5ff4325b06821e90cab70dcfe41ac1b6209b2` |

Each receipt records exit code zero, stable inputs, warnings as errors and all six output parts. The original exhaustive audit covers twenty origins, 538 declarations, 175 private declarations and 260 required public heads. The `CompactRelative` origin contributes 23 declarations, seven private, and all twelve required public heads.

These are **qualified existing receipts**, not a new compiler run. Durable receipts, audit, provenance and independent review are in [the parent publication packet](https://github.com/gexahedron/unit-vector-flows-lean/tree/14389c1bebb71335e2ad8bbecb51409c475c9fc8/blueprint/evidence/native-relative-continuation-curvature/parent-strict-run-47782169343). Its [bounded source review](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/blueprint/evidence/native-relative-continuation-curvature/parent-source-review.md) explicitly accepts these exact constructors while preserving the original `continuation-analysis--parameter-data` action as Open. The original action additionally mentions a finite one-way selected-`K` face. The constructed inverse family has its identity at the finite zero-neck face and the ordered selected comparisons at the broken end; it does not have that additional one-way finite face. The proposed compact inverse argument needs exactly the former geometry. Removing its duplicate data obligation does not promote or silently rewrite the broader original action.

## Outgoing attachment: reusable ingredients and the exact missing producer

The actual outgoing index is `(insert edge stage, true)`. Write `L` for the vertex constraint, `K` for that inserted ordinary stage and `Φ` for `nativeTraceEdgeEndHomeomorph`. The selected outgoing datum counts full chords and strips for `(L, Φ(K))`. A compact fixed-boundary continuation between its equation data and ordinary equation data does not by itself identify those carriers: `StripData` does not contain the boundary subsets.

The existing construction is substantially reusable:

| Ingredient | Existing exact source and its scope |
| --- | --- |
| Actual outgoing map and its support | [NativeCylindricalEndAmbientMap.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeCylindricalEndAmbientMap.lean): `nativeTraceEdgeEndHomeomorph_image_edgeStage_insert` identifies the full image support, including the caps and unchanged darts. |
| A specified path from identity to that map | `nativeTraceEdgeEndHomotopy`, with exact zero/one and selected-edge formulas. Its local path is `shear(-t) ∘ rotation(t)` in [NativeCylindricalTraceSphereEnds.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeCylindricalTraceSphereEnds.lean). This is a continuous homotopy assembled from the already smooth complete native Hamiltonian flows. |
| Symplecticity | [NativeCylindricalEndsLagrangian.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeCylindricalEndsLagrangian.lean): `edgeHamiltonianFlow_mpullback` holds at every local flow time, and `nativeTraceEdgeEndMap_mpullback` proves it for the actual ambient time-one map. |
| Full original outgoing integral character | [NativeCylindricalEndCoefficients.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeCylindricalEndCoefficients.lean): `nativeTraceEndUpperBrane` is the actual image brane, and `nativeTraceEndUpperBrane_evaluate_true` evaluates the original stage degree vector on the inverse pair map. [NativeCylindricalEndCoefficientTrace.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeCylindricalEndCoefficientTrace.lean) fixes the selected component's factor two and retains every other edge component. |
| One derived endpoint gauge for a time-dependent map | [ClockedSquareCoefficientGauge.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/ClockedSquareCoefficientGauge.lean): `exists_clockedSquare_endpoint_gauge` applies to arbitrary complete square maps and full chord paths. Its disc-character hypothesis can be obtained here from the actual image-brane formulas, rather than imposed as a new desired scalar equality. |
| Surjectivity after a complete bounded gauge has been supplied | [FibreGaugeConjugacy.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Native/StripAnalysis/FibreGaugeConjugacy.lean): `stripJetOperator_intertwines_fibreMap` and `surjective_stripJetOperator_iff_of_fibreGauge` consume inverse bounded fibre maps and actual first-jet coefficient covariance. They do not construct those inputs for this outgoing target gauge. |
| Fixed-pair continuation families after the transported datum exists | [ContinuationData/CompactPairs.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/ContinuationData/CompactPairs.lean): `exists_compactContinuationFamily` supplies both ordered families for arbitrary compact strip data. The inverse-family constructors above can then consume their actual selected members. |

The missing bridge is a target time gauge for the independently prescribed path `Φ_t`, applied to the already selected outgoing equation. If `u(s,t) = Φ_t(v(s,t))` and `G_t` generates `Φ_t`, the intended pulled datum on `(L,K)` has

\[
\widetilde J_t=(D\Phi_t)^{-1}J_t(\Phi_t(-))D\Phi_t,
\qquad
\widetilde H_t=(H_t-G_t)\circ\Phi_t.
\]

These formulas describe the needed construction, not a theorem proved by this packet. They must be attached to the project's exact Hamiltonian convention and to the full chords `t ↦ Φ_t^{-1}(x(t))`, solution maps, translation quotients and retained weighted operators. The path is independent of the strip coordinate, so translations should commute; smoothness on the compact target supplies a route to bounds. Neither observation alone proves the required completed-operator transport. One must also use the resulting actual fixed-pair families in the regular selection, without replacing the originally selected ordinary or cylindrical endpoints.

The existing `chordFinalFrameData`, `chordFinalFrameModuliHomeomorph`, and `exists_chordFinalFrameStrip_endpoint_gauge` are narrower: they use the datum's **own** Hamiltonian flow, set its Hamiltonian to zero, move the lower boundary to its time-one image and leave the upper boundary unchanged. `NativeCylindricalEndWeightedImage` applies that same construction to every end index, including `true`; it therefore retains `Φ(K)`. The initial-frame construction [ChordFlowUntwisting.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Floer/V4/PairExistence/ChordFlowUntwisting.lean) fixes the lower boundary but changes the upper boundary to the inverse image of `Φ(K)` under the datum's own time-one flow. There is no equality identifying that independently chosen flow with `Φ`. `NativeCylindricalEndGraphNormalization` derives its original-stage comparison only at `(s,false)`. None supplies the prescribed `Φ_t` pullback above. A constant ambient conjugation would move the lower vertex constraint as well, and there is no theorem asserting that the selected outgoing map preserves it.

Thus the new outgoing producer should remain Open. Its coefficient part has a strong existing route and its subsequent interpolation is already available, but its actual equation/carrier/operator attachment is additional work. The targeted source review found no exact native producer that removes this action.

The already pinned external dependency also reduces the prospective adapter work. At TauCeti revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, the following declarations already exist:

| Native attachment step | Pinned TauCeti ingredient | Remaining specialization |
| --- | --- | --- |
| Smooth pulled almost complex structure for a varying `Φ_t` | [AlmostComplex/Pullback.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Pullback.lean): `SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff`; `SmoothTwoForm.Compatible.pullback` | Supply the exact jointly smooth ambient `Φ_t` and inverse, and identify the original Q boundary structures after pullback. This is genuinely a varying-diffeomorphism theorem, not just a fixed target map. |
| Native Hamiltonian covariance | [Hamiltonian/Manifold.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Hamiltonian/Manifold.lean): `SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp` and `IsHamiltonianVectorField.mpullback` | Identify the prescribed path's velocity and subtract its Hamiltonian in the actual Q residual. |
| Exact Hamiltonian path obtained by composing the selected flows | [Diffeotopy/Flow.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Diffeomorphism/Diffeotopy/Flow.lean): `globalFlowDiffeotopy`; [Flux/Hamiltonian.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Flux/Hamiltonian.lean): `Diffeotopy.isHamiltonian_globalFlowDiffeotopy`, `Diffeotopy.IsHamiltonian.trans` and `.symm` | Attach the actual selected-edge ambient product map and the real-time extension required by `StripData`. The diffeotopy API uses `[0,1]`, and its `HasHamiltonian` reads the Hamiltonian along the motion, so these conventions must be converted explicitly. |

The four external files were checked byte for byte against that pinned Git revision; no dependency upgrade is proposed. They provide differential-geometric foundations, not this project's full native chord, strip-moduli or weighted operator theorem. Thus the outgoing action need not recreate Hamiltonian pullback theory, but it still contains several real adapter layers and cannot be counted as discharged.

## Why compact endpoint regularity remains an attachment

The existing ordinary theorem gives surjectivity of the particular retained `selectedSection ... u` linearization at the original weight. Its contract is explicit about that operator. Proper stages, stationary strips and the protected split base are handled by distinct existing producers; the proper-stage chart does not even have a base-stage instance. See [StageRegularity/Interfaces.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/StageRegularity/Interfaces.lean).

The compact relative attachment [exists_compactRelative_nativeContinuationSection](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeRelativeContinuationSectionCompactAttachment.lean) constructs a `FixedSphereProductReadout`, tube and weighted section at the actual relative solution, with the original weight and full endpoints. It proves the exact native state-derivative formula. Its statement expressly does not assert Fredholmness or onto-ness. The construction calls `exists_fixedSphereProductReadout`, so its frame/tube need not literally be the original ordinary stage chart or original end chart.

At `T = 0`, equality of the continuation datum with `ofStripData A` is enough to identify the native equation, but it does not identify two independently constructed bounded operators on different completed coordinate spaces. The existing same-tube exact-data formulas are useful inputs; they do not prove the missing transition's boundedness, boundary-plane compatibility and intertwining at the retained weight.

There is relevant reusable infrastructure: `surjective_of_denseSpan_intertwining_of_isFredholm` and bounded `Lp` frame multiplication in [CylindricalRegularity/Conjugacy/Transfer.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/CylindricalRegularity/Conjugacy/Transfer.lean). Existing mixed-stage frame-change theorems are tied to the two canonical mixed-stage cores, so they cannot simply be instantiated with an arbitrary new compact continuation tube. One could instead construct the zero-face section in the original retained tube. Either approach still needs a concrete original-chart/readout attachment, including the base and the outgoing native end. No theorem found in this review supplies it automatically.

Thus the new node should remain Open with its exact same-weight operator requirement. Choosing a smaller downstream weight, assuming a transition is onto, or citing compactness of the isolated carrier would hide the missing work.

## Why common endpoint selection does not presently remove the comparisons

[OrdinaryStageFamily](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/OrdinaryStage/Interfaces.lean) fixes the empty stage to the selected product of local first-height data and, when the final supports are disjoint, fixes the final Hamiltonian to zero. Proper height stages have the shared generic height Hamiltonian and round structure near their complete chord graphs.

[EndFamily](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Unconditional/CylindricalEndData/Interfaces.lean) uses one common height Hamiltonian at every `(stage, Bool)` index. Its `false` end has the ordinary upper boundary structure, while its `true` end has the actual Hamiltonian-image upper brane and pushed structure. The three end indices of an edge replacement are `(insert edge stage, true)`, `(stage, false)` and `(insert edge stage, false)`.

For intermediate ordinary stages, arranging equality with a suitable `false` end is plausible when the ordinary axes are chosen to be the same height. It is not the present independent selection contract. More importantly, it does not identify the protected empty stage's product Hamiltonian, the disjoint final stage's zero Hamiltonian, or the outgoing Hamiltonian-image pair with the common end datum. A shared relative selector would therefore require new restricted-family transversality and a changed common-weight/selection interface; writing `P = Q` would not provide it.

One possible terminal optimization is to choose the common generic height sufficiently small that disjoint compact supports still have no chords. The finite-dimensional generic-height existence proof uses a dense complement of a null set and could plausibly be strengthened to a prescribed small ball. That would still require the exact flow-closeness/chord-empty adapter and a revised terminal witness. It would leave the protected base and outgoing comparison untouched, so it is not credited as a current saving.

Restricting to one nested ordering of edge replacements can reduce the number of instances. It does not remove a currently Open analytical theorem family by itself.

## Fixed-Hamiltonian triangular continuation: precise possible alternative

There is a useful finite algebra argument that avoids an inverse homotopy **if** an appropriate continuation can be constructed. Suppose both ends have the same Hamiltonian and fixed boundary pair, and the Hamiltonian is independent of the source coordinate throughout the continuation. Only the almost complex structure varies. Work on the finite set of original full chords and count actual index-zero strips.

For a directed cycle of such strips, the Hamiltonian endpoint corrections telescope. If the original relative monotonicity and actual Fredholm-index/Maslov attachment identify the concatenated cycle's area with its total index, that area is zero. Each strip has nonnegative energy, so every level in the cycle has zero energy and is stationary. Consequently the off-diagonal support graph of the continuation matrix is acyclic. With the actual stationary contribution normalized to one, the matrix has the form

\[
F=I+N,\qquad N^n=0,
\qquad F^{-1}=\sum_{k=0}^{n-1}(-N)^k,
\]

where `n` is the number of original full chords. This is a finite inverse over the original coefficient field; there is no Novikov completion. The intertwining identity `Fd = d'F` then transports `ker d ⊆ im d` without requiring either square to vanish.

This reasoning does **not** show that all nonstationary index-zero strips are absent. Distinct-ended strips can have positive energy because of endpoint action offsets. It excludes directed cycles, not all edges. It also avoids assuming an action is single-valued: the required statement is the original class/index/area relation for a *closed cycle*. Existing same-ended autonomous energy comparisons in `NativeSelectedStageFixedIndexEnergy.lean` do not yet supply that continuation-cycle attachment.

The present selected compact continuation is not automatically of this special form. `CompactContinuationFamily` contains an `AdmissibleContinuationFamily` whose regularization uses source-dependent Hamiltonian perturbations in the core. Even when the endpoint Hamiltonians agree, its selected member generally has nonzero curvature. Equality of endpoint Hamiltonians is insufficient for the telescoping zero-energy cycle argument.

There are two possible replacements, both with real costs:

1. Construct and regularize a family varying only the almost complex structure, relative to the original endpoints and chord collars, with the original weight. Existing same-Hamiltonian `domainContinuation` constructions supply data, but not the required relative regularity theorem for arbitrary retained P/Q pairs.
2. Keep the current Hamiltonian-perturbation family, choose its parameter in a sufficiently small ball, and prove a uniform small-perturbation diagonal theorem. The needed ingredients are an off-diagonal energy gap, the actual index/class/curvature relation, and a unique thin diagonal solution of weight one. The existing `exists_oneParameter_for_paperContinuations_mem_ball` supplies the small regular selection, but not that diagonal theorem or global capture of all small-energy solutions.

The protected split base and the outgoing Hamiltonian-image comparison also do not generally have equal Hamiltonians on the same pair. Therefore neither version currently replaces all three compact inverse comparisons. The triangular method is a concrete future option for a restricted same-Hamiltonian interface, not a basis for deleting the existing compact homotopy obligations now.

## Resulting bookkeeping rule

Count the literal native weight adapter as source work completed once its fresh checks pass. Remove the duplicate compact data construction from the proposed remaining work by binding directly to the existing definition and exact theorems, and separately charge the outgoing fixed-pair attachment that those definitions consume. Keep compact endpoint regularity and counted compact inverse homotopies explicit. In particular, do not erase the existing homotopy actions whose scope the proposal broadens to compact fixed-boundary cases; their increased scope is real remaining work even if the number of graph records is unchanged.
