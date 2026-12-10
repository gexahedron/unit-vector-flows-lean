# Independent review: disc class determines recovered index and energy

Review date: 10 December 2026. Source inspected at `717b24503cb7d36351ad7780c12c8680666de581`.

## Verdict

The original class identity in `collar-coverage--disc-class-addition` implies both `collar-coverage--disc-recovered-index-two` and `collar-coverage--disc-total-energy` by existing theorems on the original data. The same common threshold supplied for the class identity works for both conclusions. There is no additional geometric construction, regularity condition, replacement selection, analytic estimate or limiting argument.

Keep the common-threshold class-addition action and its still-needed native recovery/smoothing producer. The two separate Open numerical-consequence actions can be retired from the active proof graph and preserved in history with the following derivations. This review does not promote or assume the missing recovery construction or its class identity.

## Ordinary stages: exact class and index

Fix the original member P, any stage s, its original full chord z, one original lower or upper Maslov-two face element, and a native recovery `g : Strip (P.data s) z z`. Let c_z denote `chordStationaryStrip (P.data s) z`. The class-addition action supplies precisely

`[g] = [c_z] + disc_side(a)`.

Its ordinary labels are `stripLabels G.vertexConstraint (edgeStage s)`, and its disc class is the original fibre element's `a.1.val`.

For s ≠ ∅, `selectedSection_index_eq_two_of_lowerClass` in `ClassIndexTwo.lean` and its upper-side counterpart give
`index (D selectedSection(g) at 0) = 2`.
They use the exact retained `selectedSection` for the same P, original weight and `StageWeight` evidence. The proof compares against the stationary strip, whose retained full index is already zero, and reads the actual disc's Maslov value from the original fibre subtype. It neither assumes an index nor subtracts translation.

For the empty stage, and also uniformly for all stages, `retainedIndex_eq_two_of_lowerClass` in `SmoothingBaseIndex.lean` and `retainedIndex_eq_two_of_upperClass` have **arbitrary** `{s : Finset E}`. Their only base-specific data are the same already retained product-chart choice Q and its `RetainedBaseRelativeEvidence`. They conclude `retainedIndex ... hw Q g = 2`. The proof performs the empty/nonempty case split, so it covers the precise derivative index required by the recovered-index record, including the base chart at its own centre.

This is the original selected Q, with its existing registered relative law. No new base product choice or relative-index proof is needed.

## Ordinary stages: exact physical energy

The necessary all-stage nondegeneracy producer already exists:
`JainFirst.Unconditional.OrderedLevels.stageNondegenerate` in
`JainFirst/Unconditional/OrderedLevels/Nondegenerate.lean`.
It proves `StageNondegenerate G φ axes F aL` for every original member and every stage. Its empty case uses the literal `P.base` and `vertexProduct_baseStage_nondegeneratePair`; its height case uses the same member's generic axes and Hamiltonian; its disjoint final case is vacuous. Thus applying it to the retained P, s supplies the exact native pair-nondegeneracy hypothesis, including s = ∅.

Set `N = ∑ e, polygonDegrees G φ (mixedStagePairClassMap G s ([g] − [c_z])) e`.
The following existing theorems compose on this same class.

1. `mixedStageClosedDeterminantMaslov_lowerFace` in `ClassIndexTwo.lean` or `..._upperFace` gives the actual closed Maslov number of g − c_z as 2. These theorems quantify arbitrary s, not only nonempty stages. They derive the exact signed disc class with `mixedStagePairClassMap_disc_lower/upper` and use the original face's Maslov-two subtype condition.

2. `nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree` in `NativeSelectedStageEnergyDegree.lean` gives this same Maslov number as 2N. Its type has `{stage : Finset E}` with no nonempty-stage premise. It compares the literal original graph degree on [g] − [c_z], with the same sign and class map. Integer cancellation therefore yields N = 1.

3. `mixedStage_energy_sub_eq_two_pi_mul_graphDegree` in `MixedStageSelectedEnergyDegree.lean`, supplied with the same native nondegeneracy, gives
   `E(g) − E(c_z) = 2πN`.
   Its type also permits every stage, including the empty stage. It uses the two original complete ordered end paths and the physical energy of `P.data s`, not an auxiliary energy.

4. `chordStationaryStrip_energy` gives E(c_z) = 0, hence E(g) = 2π.

Alternatively the second step can be read separately on the disc class:
`mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees` and
`mixedStageDiscMaslov_some_eq_two_sum_stageDegrees`, followed by
`polygonDegrees_disc`. The latter stage theorem is explicitly all-stage. The closed-difference bridge above already packages those exact readbacks and avoids an extra class adapter.

No Fredholm-index theorem is needed for this energy conclusion. There is no energy-concentration limit or uniformity estimate: once the original class identity holds, the original same-ended energy formula determines the energy exactly.

The native vertex and stage Maslov-degree source comments still contain historical “SOURCE-ONLY, UNCOMPILED” prose. Their actual strict proof and mathematical acceptance are recorded in `blueprint/evidence/native-maslov-degrees.json` and their two Proved blueprint actions. The original source itself is inspected here; the obsolete comment is not a remaining obligation.

## The local trine datum

For the selected local datum S = F.data aL, the class-addition action supplies

`[g] = [c_z] + (trineNativeBoundaryClosedClass side b).val`.

This is exactly the class hypothesis in `SmoothingTrineIndex`.

- `trineFace_nativeIndexTwo_of_originalPacket` takes the original local packet and the same existing `LocalRelativeChainEnergyIndexAt` law at the original weight. It supplies both existence of a certified native realization of index two and uniqueness of that index among all certified native realizations, exactly `TrineNativeIndexTwo`.
- `trineSameEnd_classArea_eq_energy` identifies the same strip's native class area with its original physical energy for 0 < εL < π, already fixed by the local datum.
- `trineFace_classArea` evaluates the stationary-plus-disc class as 2π. Rewriting the class identity gives E(g) = 2π.

The local relative-chain cap is already part of the retained initial selection required by the index action; the migration must preserve that selection and its original packet. It must not claim the result for a different local selection lacking that law. The direct energy argument itself uses only the original local datum and class identity.

## The common threshold

The class-addition action already quantifies one ε′ > 0 before the complete finite face carrier, and then gives the exact class identity for every face and every 0 < ε < ε′. Every theorem above is pointwise in g with no further smallness, late-cut or scale hypothesis. Use this same ε′ for the numerical index and energy consequences.

Consequently there is no second common-threshold construction hidden by the retirement. The retained class action still depends on the genuine-smoothing comparison and native recovery; all their open section, correction, regularity and geometric work remains.

## Reviewed source and proof evidence

The exact types and proof terms were read in:

- `JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean`;
- `JainFirst/Unconditional/DiscFaceIndex/SmoothingBaseIndex.lean`;
- `JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean`;
- `JainFirst/Pairwise/NativeSelectedStageEnergyDegree.lean`;
- `JainFirst/Pairwise/MixedStageSelectedEnergyDegree.lean`;
- `JainFirst/Pairwise/MixedStageDiscClassDifference.lean`;
- `JainFirst/Pairwise/MixedStageVertexMaslovDegree.lean`;
- `JainFirst/Pairwise/MixedStageStageMaslovDegree.lean`;
- `JainFirst/Unconditional/OrderedLevels/Nondegenerate.lean`;
- `JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean`.

These are existing source results. The accepted catalogue records are `local-index-gluing--disc-face-index`, `ordered-levels`, `degree-energy-bound--vertex-maslov-degree`, `degree-energy-bound--stage-maslov-degree`, `degree-energy-bound--proper-stage-fixed-index-energy`, and `degree-energy-bound--proper-stage-physical-energy`; the last two names are narrower than some helper theorem types, so this review explicitly checked the unrestricted all-stage binders rather than inferring them from the titles.

This is an independent mathematical implication/source review, not a new compiler run or a claim that the still-open class/recovery action has been formalized. It justifies removing two duplicated active obligations because their exact conclusions follow from the retained common class action and already checked source theorems.
