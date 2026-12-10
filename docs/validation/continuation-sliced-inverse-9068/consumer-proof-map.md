# Exact consumer and native proof map

Independent reader review, 10 December 2026. This map concerns only
`continuation-maps--breaking-sliced-inverse`; it does not reserve or promote
an adjacent action. The main baseline is
`30dfdad5fc88cc08436c3f1e4a98f24134aad287`.

## Mathematical result currently supplied

The new argument constructs a one-phase inverse from actual component
operators, two exact cut/patch partitions, quantitative commutator bounds,
and an approximate physical translation column. The full operator's
right inverse, finite kernel, kernel dimension, slice injectivity, and
augmented invertibility are conclusions, not assumptions of the component
assembly theorem.

For local right inverses `Jᵢ`, source patches `pᵢ`, and target cuts `cᵢ`,
the splice is literally

\[
S=\sum_i p_iJ_ic_i.
\]

The target partition proves the exact forward defect formula. Independently,
correcting each source cut `aᵢ` by `JᵢDᵢaᵢ` injects the full kernel into the
product of the local kernels, by the source partition and reverse error
absorption. A continuation kernel of dimension zero and one autonomous
kernel of dimension at most one therefore bound the full kernel dimension
by one. The approximate physical column proves the missing lower bound and
the physical phase transversality. Nonzero scalar normalization preserves
the exact original phase kernel.

These are substantive supporting results for the paper's gluing step.
Their native quantitative premises remain to be constructed for the
retained continuation frames. This document does not convert those premises
into a proved original action.

## Exact original derivative

Let `S := T.frames R hR`, where `T` is the same retained continuation
frame family used by the physical phase and downstream corrections. Set

```lean
D := fderiv ℝ S.sectionMap 0
```

The existing theorem
`ContinuationBreakingNonlinear.framedSection_fderiv_zero` in
`JainFirst/Unconditional/ContinuationBreakingNonlinear/Core.lean`
identifies this derivative with the literal
`S.tube.spatialLinearization S.background ...` for the same coefficient
data. It uses
`FramedSectionAt.hasFDerivAt_sectionMap_zero` from
`ContinuationBreakingFrames/Restored.lean`.

The restored section generally has a nonzero constant offset at its
preglue centre. The derivative of the constant offset is zero, so this exact
identity preserves
the original restored equation without requiring the centre to solve it.
Replacing the continuation operator by an autonomous operator, a selected
unrelated chart, or a zero-Hamiltonian operator would not establish this
identity.

## Exact completed cut and patch identities

`JainFirst/Native/StripAnalysis/FibrePartition.lean` already supplies:

- `StripFibreMap`: a smooth fibre map, bounded with bounded first jet,
  carrying the actual lower and upper boundary planes in the stated
  direction.
- `StripFibreMap.sourceMap δ 4`: its map on the original weighted trace
  completion.
- `StripFibreMap.targetMap 4`: its map on the actual `L⁴` target.
- `stripFibrePartition_source`: a pointwise finite identity
  `∑ᵢ Bᵢ(z) Aᵢ(z)=id` gives the exact source operator partition.
- `stripFibrePartition_target`: the same pointwise identity gives the exact
  target operator partition.

The source result recovers all weighted derivative slots through the
injective weak value map. It requires the retained nonnegative weight,
not an unweighted replacement. A geometric construction can feed these
theorems directly into the new `exists_onePhaseInverse_of_component_cuts`.

This does not yet construct the specific fibre maps for continuation
breaking. The frame records provide genuine fixed component transports and
bounded retained splice frames, but those frames are related to component
charts by fixed transports and constant rotations. They are not
definitionally equal to an independently selected native component chart.
The required two directional commutator estimates must be proved in the
actual completed norm.

`SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap`, in
`JainFirst/Floer/V4/PairExistence/SpatialStripFrameConjugacy.lean`, is an
available exact transport theorem. Its premise is the full four-term
first-jet identity of the physical coefficients; equality of centre values
alone is insufficient.

## Preserving the physical phase

The concrete phase constructors in PR 143 are inspected at
`22ae26adfe77c13985f3ca9af270aec517201d19`. For negative compact and moving
breakings, their functional is literally

```lean
F.phase.test.sourceFunctional hδ R.val
  (F.comparison R).toContinuousLinearEquiv
```

or the same expression with `F.alignment R`. The positive versions use
`-R.val`. Both comparisons are linear isometries of the original fibre.
The test and physical reference chart are fixed before the neck length.

`InteriorPhaseTest.exists_uniform_neckScaled_source_bound`, in
`JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhaseBound.lean`,
already bounds the same functional after multiplication by
`Real.exp (δ * |a|)`, uniformly over shifts and boundary planes, for a
fixed fibre equivalence. The proof uses the fixed compact test support and
Hölder duality. Its extension uniformly over varying isometries would use
their norm bound one and the same fixed covector norm. That extension would
apply to these concrete continuation phases without changing their
kernel, reference chart, or physical covector. It is a proposed native
step, not a theorem proved by this review.

The abstract `OriginalPhysicalPhaseSlice` record hides the concrete
`sourceFunctional` representation behind its full-region pullback clause.
An application to an arbitrary already supplied record must either prove
the functional agrees with the concrete constructor or derive its bound
from that actual reference data. Choosing a different phase record does
not establish the same-phase consumer contract.

For the patched physical column, the original autonomous translation must
be transported to the same retained frame, localized, and normalized in
the original growing weight. Existing local-trine lemmas
`left_canonical_patched_phase_error` and
`right_canonical_patched_phase_error` in
`NativeTrinePhysicalPhaseSliceInverseIntegratedResponse.lean` illustrate
the correct signed weights and the fixed compact test response, but their
actual patch-map premises must be proved for the continuation construction.

The new `ker_smul_phase` proves exact kernel equality for every nonzero
normalizing scalar. No norm estimate for the inverse of the *unscaled
augmented operator* is claimed or needed. Only the inverse on the inherited
physical slice receives the uniform bound.

## Immediate adapter to the slice-isomorphism statement

Once the new theorem supplies `Q`, `hDQ : D.comp Q = id`,
`hRange : Q.range = phase.ker`, and `hNorm : ‖Q‖ ≤ M`, there is no further
analytic step between those facts and the original slice-isomorphism
conclusion. Existing main code provides the exact adapter:

```lean
let e := ContinuationBreakingIndex.sliceEquivOfRightInverse
  D phase Q hDQ hRange
```

It has type `phase.ker ≃L[ℝ] Y`. Its forward map is literally the
restriction of `D`; its inverse is literally `Q` with its codomain
restricted to `phase.ker`. The theorem
`norm_sliceEquivOfRightInverse_symm` gives

```lean
‖e.symm.toContinuousLinearMap‖ = ‖Q‖
```

so `hNorm` transfers with no loss of constant and no norm substitution.
All these declarations are in
`JainFirst/Unconditional/ContinuationBreakingIndex/RightInverse.lean`.
In particular, exact range equality and the right-inverse identity already
imply injectivity of `D` on the slice; an extra premise asserting slice
injectivity is unnecessary.

## Adapter to the existing coherent-correction consumer

PR 193 was inspected at
`ffd0d8cbefd46a9983df55c9f03e3f8ea9d3b5ea`. Its
`ContinuationCoherentCorrections.FramedSliceInverse T phase` has exactly
the following fields, all directly supplied by a common-bound inverse
theorem on the same retained family:

| Consumer field | Source of its value or proof |
| --- | --- |
| `bound` | The single common `M` |
| `bound_pos` | The proved `0 < M` |
| `neck` | The single later `N`, increased to include all original starts |
| `start_le` | The original family start is at most `N` |
| `inverse R` | The proved `Q` at the same member and real neck `R.val` |
| `right_inverse R` | The exact `D.comp Q = id`, with `D = fderiv` of that frame's section |
| `range_eq R` | The exact `Q.range = phase.ker` on that same source |
| `norm_le R` | The unchanged bound `‖Q‖ ≤ M` |

The `Ici` reindexing changes only proofs of inequalities. It does not
identify different sources or select different tubes. For finite carriers,
per-member constants may be replaced by finite maxima and thresholds by
one later neck; the outer common constants must precede all breaking and
neck quantifiers in the final statement.

The new `exists_common_onePhaseInverse_of_finite` in `Finite.lean`
performs precisely that last quantifier step, allowing both source and
target to depend on the member and neck. It uses upper bounds for the
finite ranges of the per-member constants and takes `max 1 B` for the
common positive bound and `max start N` for the common neck. The result
also covers an empty carrier; no finite sample is substituted for the
actual allowed carrier.

PR 193's main theorem takes `continuousRetainedPaperFrames`, then forms
`OriginalFrameData.ofFrames` from those exact frames, and uses
`physicalPhaseExtension` of the supplied `OriginalPhysicalPhaseSlice`.
The original continuous family cannot be replaced by a separately chosen
`retainedPaperFrames` witness. The consumer does not demand continuity of
the inverse map in the neck; it derives continuity of the unique corrected
zeros from its separate equation and phase continuity hypotheses.

A second consumer independently confirms this interface. The owner of
value uniqueness, claim 198 / PR 199, posted the exact field mapping in
[issue 210, comment 7572183872](https://github.com/gexahedron/unit-vector-flows-lean/issues/210#issuecomment-7572183872).
Its source `ContinuationBreakingValueUniqueness/Family.lean` at
`8c998850b742fd914948b36512b6493a35994093` was read: `SuppliedCorrections`
retains the same threshold, positive inverse bound, original phase,
inverse, actual derivative composition identity, exact range equality,
and source norm. Its remaining fields come from the same coherent
correction. It adds no new geometric obligation to the sliced inverse.

## Remaining original-action proof obligations

The proof map reduces the original action to specific native estimates:

1. Construct plane-preserving cuts and patches and the two exact completed
   partitions for the retained compact and moving continuation tubes.
2. Obtain the component right inverses at the retained weight, and prove
   the continuation kernel rank zero and autonomous translation kernel
   rank one on those literal local operators. Onto-only chart transfer and
   directional selection conjugacy cannot be strengthened by assertion.
3. Bound both forward and reverse commutators and the factor norms,
   uniformly as the neck grows.
4. Prove the same scaled physical phase bound and construct its actual
   patched translation column with vanishing equation defect and phase
   response tending to one.
5. Apply these constructions to every required paper constructor, both
   signs and moving directions, the empty stage, and the complete finite
   allowed carriers, while retaining the same selected frames and phase.

The manuscript in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, Section 3, uses
ordinary continuation for the chain equivalences and the corresponding
low-dimensional boundary calculation. The action is the explicit analytic
gluing ingredient behind that use. The supporting algebra reviewed here
matches that ingredient and exposes its remaining native estimates; it
does not establish the manuscript's full continuation claim on its own.
No contradiction with the paper was found in the reviewed algebra, and no
manuscript alteration is justified by this supporting result.

## Independent source-review receipt

The following exact sources were independently read. Their stated generic
implications pass source-level mathematical review:

| Source | SHA-256 |
| --- | --- |
| `Algebra.lean` | `a2a1fc7e5ffadfdf13974f4251a5afaab6e5f8416c242899164273c6abf1504c` |
| `Uniform.lean` | `49d0d27c1999649dcdcfd3c96930c6e186dbcec3b17dd76a6f90b5d719d9b0eb` |
| `TwoPatch.lean` | `c7881fe27ec739ad4e6747abb76f535e2daaf5dbb2f02b82623be54dc1ec2b2a` |
| `Splice.lean` | `fd4d1c3301fa0464927ddbbb532e131e3530f64cb39cbd04177bfef0c4ae23ef` |
| `Finite.lean` | `5327e23a8dc1ecd4cc5d20508453492cb3f9c953f18d63f65640ca299d3f2431` |

All five paths are under
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/`.
This review is not an executed Lean compiler receipt or axiom audit. It is
not original-action acceptance. A later source hash requires review of the
change before this receipt is used for that source.
