# Three further exact continuation deductions

Independent source/contract review at `0a6fe2edc75fc4c4c397a22d053b926a1aa0ea87`. This supplements [fixed-k-review.md](fixed-k-review.md); it changes no source or active graph and asserts no fresh Lean compilation.

## Decision

The following three Conditional actions have complete accepted universal same-witness deductions, with no remaining geometric adapter beyond their existing original producers. Their consumers can invoke those deductions directly. Retire the action records, preserve all original source/evidence and conditional hypothesis texts in history, and substitute their complete original dependency arrays recursively.

- `continuation-maps--breaking-limit-uniqueness`;
- `continuation-maps--breaking-value-uniqueness`;
- `continuation-maps--breaking-preglue-closeness`.

This is three more unfinished actions removed without treating any geometric producer as built. Together with the six previous recommendations the count would be 80 Open + 4 Conditional = 84 unfinished, before independent changes or concurrent contributions.

## 1. Limit uniqueness

`ContinuationLimitUniqueness.Paper.admissibleFamily_native_limit_unique` quantifies an arbitrary supplied `AdmissibleContinuationFamily`, its SAME parameter, arbitrary original boundary tracks, both full outer chords, actual native source strips and two original convergence readings. It uses only nondegeneracy of the actual symplectic form and the exact negative/positive end collars already stored in that family. It is not conditional on an extra compactness, energy, index or chart realization.

The `NativeLimit` carrier is precisely the disjoint union of the native continuation fibre and two sigma-types retaining the full middle chord, literal unshifted K component and autonomous translation quotient. `NativeConverges` at an interior point is exactly convergence of the native compactified maps, with no energy or derivative premise added. At a negative/positive end it requires the original component SmoothReadings, original signed escaping shift and total physical energy convergence. Those are exactly the still-Open broken/unbroken convergence suppliers. Same-end, opposite-end and interior/broken uniqueness are all included.

Its restriction `admissibleFamily_indexOne_limit_unique` accepts any given original index function. If the eventual consumer presents index one by the existential retained regular chart predicate rather than a global index function, simply use the stronger native theorem on the subtype's underlying strips; no index function is selected and no derivative equality is required by uniqueness. The allowed finite face carrier embeds by its existing literal middle chord/components into `NativeLimit`. Equality in that carrier follows from equality of those existing components and proof irrelevance; no geometric quotient changes.

Every one of the nine `PaperContinuation` cases stores the same admissible family interface used by this theorem. The compact and cylindrical ambient tangent models are finite-dimensional and the actual product symplectic forms are nondegenerate. A new nine-constructor Lean eliminator is not needed to apply an already universal family theorem. This review does not claim that such a wrapper was compiled.

Substitute BOTH original producers at all consumers:

- `continuation-maps--index-one-broken-convergence`;
- `continuation-maps--unbroken-limit-convergence`.

Existence, matching, indices, total-energy convergence and full-square convergence remain their original unproved obligations.

## 2. Small-valued zero uniqueness

`ContinuationBreakingValueUniqueness.Paper.paperValueUniqueness` already has the complete nine-constructor signature for arbitrary supplied `RetainedPaperFrames`, at the original `OriginalPacketCylindricalWeight`. Its compact and moving cases quantify every supplied finite allowed carrier and supplied corrections. There is no unproved selected-family wrapper.

`SuppliedCorrections` in Family.lean is a projection of C's original data: unchanged threshold and start inequality, original positive inverse bound, original phase functional, actual right inverse, its uniform norm bound and exact range equal to the phase kernel, original selected correction in that range, its zero equation and original decaying norm bound. It does NOT contain the desired uniqueness conclusion or the source-norm smallness of an unknown zero.

`exists_value_uniqueness` proves `ValueUniqueAfter S nu N` on the entire original tube region: any zero y in the SAME phase kernel, small only in its continuous coordinate values, equals S.correction. The absorption estimate controls y's original source norm internally; projected defect decay follows from the selected known zero. There is no changed norm, extra residual-decay hypothesis or assumed unknown-zero source bound.

The physical phase-to-kernel identification remains the original phase-slice prerequisite. The coherent producer retains the same inverse and phase. The existing original neck-continuous equation realization remains a prerequisite even though this fixed-equation implication itself requires no new parameter continuity. `exists_common_constants` combines positive tolerances and thresholds over the caller's finite carrier; it does not assert finiteness of the entire `BreakingIndex`. This matches the already-existing common finite carrier in C.

Substitute all FIVE original direct inputs, preserving their contracts:

- `continuation-maps--breaking-coherent-corrections`;
- `continuation-maps--breaking-nonlinear-remainder`;
- `continuation-maps--breaking-uniform-frames`;
- `continuation-maps--breaking-phase-slice`;
- `continuation-maps--breaking-equation-continuity`.

The complete original absorption proof, source audit and accepted packet remain in the archive. Its removal does not claim that the inverse, phase or correction has been constructed.

## 3. Preglue closeness on the whole square

`ContinuationPreglueCloseness.Paper.paperBreakingPreglueCloseness` proves `PaperBreakingPreglueCloseness` with an explicit match over all nine constructors. Its compact and moving definitions reduce exactly to `NativeBreakingPreglueCloseness` for the supplied member, the original boundary supports and the actual endpoint data.

That native contract quantifies the original source sequence, central strip, end representative, full middle chord, supplied chord-flow chart C, original signed centre sequence a, and necks R. Its inputs are the original central/end SmoothReadings, original total-energy convergence, R -> infinity and R-|a| -> 0, plus the same original preglue-at-length property. Its conclusion is distance in the space of continuous maps from the entire compactified square tending to zero. Residual neck and tail control are derived internally; they are not silently supplied as an extra assumption.

Use the contract's appropriate signed clause directly at the already selected representative and already phase-normalized necks. The accepted OriginalConvergence wrappers also preserve the original readings, but direct instantiation avoids even the superficial appearance of choosing a different existential representative. The theorem quantifies arbitrary C and its original `NegativeBreakingPreglueAtLength` or positive counterpart, so the exact retained chart from the preglue producer can be used without reconstruction.

Substitute all FOUR original direct inputs:

- `continuation-maps--breaking-phase-normalization`;
- `continuation-maps--breaking-preglue`;
- `continuation-maps--index-one-broken-convergence`;
- `continuation-analysis--end-jets`.

The original shift, normalized necks and actual preglue are retained. The result is not inferred just from local convergence on the components. No new extraction, energy-conservation theorem, phase choice or native coordinate adapter is needed.

## K compactification: not certified by these reports

The exact generic `FaceCollars.exists_compactification` also requires:

1. a finite actual face carrier;
2. an interior Lindelof space;
3. full locally-real charts for every interior point;
4. native interior convergence equivalence;
5. the face-tail convergence equivalence for every collar tail;
6. uniqueness of limits;
7. a subsequential limit in the original interior-plus-faces carrier for every interior sequence.

Coverage supplies item 5 once its same collars have been constructed, and the accepted uniqueness theorem supplies item 6. The retained extraction/classification/unbroken-convergence producers can supply item 7, but they must remain visibly charged. Existing source statements in `ContinuationLocalFullness.Curve` prove an ambient real coordinate at each `HasRetainedIndexOneMap` and an open embedding of each actual injective curve; they deliberately avoid assuming that an arbitrarily indexed native subtype is open. To assert item 3 for the ENTIRE chosen index-one interior, one must show its locally real open neighborhood stays in that SAME retained-index predicate, or prove an exact local-real subtype adapter. Index stability and the original C chart might give this by finite-dimensional IFT, but no exact accepted full-subtype statement has been identified in this review.

Similarly, Lindelof/separability and the precise interior convergence equality need exact original function-space carrier bindings. They are plausible generic deductions but are not proved merely by the sole direct `needs = [breaking-coverage]` array. I do not certify retirement of the compactification action without those exact attachments. This is separate from the compact-Q autonomous derivative/index lower-bound obstruction that keeps the two K classification nodes Open.

## Exact reviewed source hashes

- `JainFirst/Unconditional/ContinuationLimitUniqueness/Paper.lean`: `a60e43b58b62ff47e13e40f60445812a9b7fb5d4b64bcb2c370afb652e1fa2bb`
- `JainFirst/Unconditional/ContinuationLimitUniqueness/Native.lean`: `5d5b4deac4bbd6ab3d5c19f516047935da09562c0cb408b2214bad2047d948b4`
- `JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Family.lean`: `e23f1453c5263070a182308f2ad9440696bfceaa87677f331acce3a46c509630`
- `JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Classes.lean`: `30b8aba1b29b8cd0719d9e2be4e04fdaf16b88eb1d748b537e2c420f9dbb7eac`
- `JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Paper.lean`: `115c3e93523e922dbfdf237d14f5349c2dfc10d2b2ff23006b8954a84fcc644b`
- `JainFirst/Unconditional/ContinuationPreglueCloseness/Paper.lean`: `72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574`
- `JainFirst/Unconditional/ContinuationPreglueCloseness/NativeProperty.lean`: `fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575`
- `JainFirst/Unconditional/ContinuationPreglueCloseness/OriginalConvergence.lean`: `d4a548cb825de34eaf129108646be851a10e693cee6e8bba0b0d41cc6c168926`
- `JainFirst/Unconditional/ContinuationLocalFullness/Curve.lean`: `bf2ddb15f86b7ce9076c168bbd8697b2dee78618ce515cb21a6872bf69f26954`
