# Independent review: nearest original probe selection and occupied direction

Reviewer: claims_audit. Repository: gexahedron/unit-vector-flows-lean. Coordination action: #242.

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/OriginalProbeSelection.lean`, Git blob `8862f3cd51a7c93c7842d62ed05050d7434a5ba1` (134 lines).

## Public inventory

Four theorem heads, all in `JainFirst.Unconditional.ContinuationBubbles`:

- `exists_strict_nearest_finite_probe`
- `MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe`
- `exists_strict_complex_limit_of_norm`
- `exists_strict_occupied_complex_probe_limit`

No public definition or private helper is introduced. Each head has a standard-three-axiom guard.

## Finite nearest choice

The first theorem minimizes the literal distance over a supplied nonempty finite set at every original index. The finite frequent-existence theorem then fixes one member, and strict extraction retains its comparisons against every member of that same set at every selected index. It does not merely select a changing minimizer or restrict comparison to one bubble type.

I checked the actual pinned Mathlib signatures in `Data/Set/Finite/Lemmas.lean` (exists_min_image), `Order/Filter/Finite.lean` (Set.Finite.frequently_exists), and `Order/Filter/AtTopBot/Basic.lean` (extraction_of_frequently_atTop). Their hypotheses and quantifier order match the proof.

The forest corollary instantiates that finite set with exactly the original indices whose recorded parent is `some (parent,q)`. It includes plane children as well as boundary children. It preserves the given forest's parent function, the original packing centers and the original probe sequence; only a strict source selector is returned. It does not assume or conclude extra geometric ancestry properties for a weak forest.

## Occupied normalized direction

A positive finite norm limit gives an eventual compact closed-ball bound in the actual complex source plane. The proof uses the pinned `IsCompact.tendsto_subseq'` theorem, which accepts frequent membership, so no unwarranted all-index bound is needed. Norm continuity and uniqueness of limits show that the extracted complex limit has exactly the positive limiting norm and is therefore nonzero.

The final theorem unpacks the repository's actual `RadialComparable` definition. Eventual positivity of the original retained width makes the normalized complex norm equal to literal probe distance divided by that same width. It then applies the compact direction theorem. No positivity at discarded initial indices, target compactness, new center, or rescaled width is assumed.

## Applicability and limits

The four statements supply precisely the finite-choice and complex-direction steps identified in the earlier probe-geometry audit. The nearest choice can be performed before constructing the selected child's packet; further strict refinements preserve every nearest inequality. The direction theorem is an occupied-regime selection step, not a proof of half-plane membership or of the complete occupied/vacant classification. Those remain the responsibility of the geometric and radial consumers.

Independent mathematical and source-contract review passes. This note reports no Lean compilation, exhaustive origin audit, production-inventory expansion, branch mutation, or full junction/class-conservation acceptance.
