# Independent original-contract review: composition preglue

Reviewer: `recover_audit`. Date: 11 December 2026.

Integration baseline: `955a0083379ff33fa7b0405ab27ae731784b13f3`.
Action: `continuation-homotopies--composition-preglue`.
Original action SHA-256, with sorted compact UTF-8 JSON:
`3189e892f08db4462b68537e2346f99fd39153531ad273d38776f73486f20dd8`.

## Decision

**PASS as a mathematical proof-plan deduction from existing results.**
The original action can be retired without adding a replacement hypothesis
or a new geometric construction. The remaining adapter is the explicit
application and elementary three-region boundary argument below. This review
does not claim a newly compiled composition-specific Lean theorem.

The conclusion covers the same selected moving cylindrical datum at every
proper stage, including the empty stage, and both directions of the
round-trip track. The original component solutions, matched complete chord,
outer complete chords, relative parameter, weight and continuation families
are retained. Finiteness and all original analytic suppliers must remain in
the active dependency closure after retirement.

## 1. The chart exists on the exact selected datum

The active assumptions specify
`A = retainedData hQ W p s b`, with `edge` absent from `s`. This is not an
arbitrary positive-Hamiltonian cylindrical perturbation:
`retainedData_hamiltonian_zero` proves that its Hamiltonian is identically
zero. The original matched end is a `HamiltonianChord` of this same datum.
`Native.Gluing.chord_constant_of_zeroHamiltonian` therefore proves equality
of its entire time path with its value at `chordStart`.

The chart need not cover a nonconstant chord. The original complete chord is
proved constant; it is not replaced by an endpoint-only carrier.

`ContinuationBreakingPreglue.ClassesMoving.nonempty_movingCoordinates` and
`nonempty_movingCollarCoordinates` inspect the exact lower graph brane and
the exact upper brane. Their proofs use the actual Lagrangian embeddings
and `retained_outgoing_tangent_isCompl`, or
`retained_incoming_tangent_isCompl` with the original hypothesis `edge ∉ s`.
The required end-data certificate is the already supplied `paperEnd hQ`.
`ContinuationBreakingPreglue.Paper.SelectedMovingBreakingPreglues` exhibits
this specialization to `retainedData` and the selected comparison family.

For complete clarity about the chart's boundary image, select the explicit
zero-Hamiltonian chart witness used by
`EndCoordinates.nonempty_zeroHCoordinates`: take the two inverse images of
the constant chord point under the original embeddings, apply
`ContinuationWeight.exists_zeroHEndRateWitness` to their transverse
intersection, and retain its `ψ`, `hside₀`, `hside₁`, `hx` and `hcenter`.
Its two linear-plane identities concern the original brane supports.
`zeroHCoordinatesOfChart` has the literal identity flow.

One must not infer the identity-flow formula just by unfolding the separate
opaque `Classical.choice` in `movingCollarCoordinates`. Using the explicit
zero-Hamiltonian witness avoids needing any additional flow-uniqueness
adapter. Choosing this chart once for each matched chord is an allowed
auxiliary-coordinate choice, not a re-selection of geometric data.

## 2. The generic splice supplies the literal representative and smoothness

Write `u` and `v` for the physical maps of the two original continuation
solutions, ordered by the left and right windows. At their common end,
the continuous compactified maps and the full face identities imply uniform
convergence over `0 ≤ t ≤ 1` to the constant chord point. These are exactly
`tendsto_stripMap_atTop_of_face` and
`tendsto_stripMap_atBot_of_face` in
`ContinuationBreakingPreglue.Coordinates`; no decay or weighted estimate
is needed for this step.

Use the existing constructor

`U_τ = StripGluing.chartPreglue ψ u v τ`.

The constructor itself gives `U_τ(s,t) = u(s+τ,t)` for `s ≤ -1` and
`U_τ(s,t) = v(s-τ,t)` for `s ≥ 1`. Only `-1 < s < 1` uses the affine
common-chart interpolation and inverse chart. These are exact identities,
not asymptotic comparisons.

`StripGluing.eventually_commonChart_preglue_mem_target` supplies both
translated source-chart memberships and the affine splice's target-chart
membership on the buffered strip `[-2,2] × [0,1]`. Its hypotheses are just
the two uniform end limits and a centered chart.

`ContinuationStrip.smooth` supplies smoothness on the entire closed
physical strip for each component. The set named `closedStrip` is the
same closed band as `univ ×ˢ Icc 0 1` in the generic smoothness theorem.
`eventually_contMDiffOn_chartPreglue` then supplies smoothness of the
literal splice including both seams at `s=-1` and `s=1`.

This verifies the original demand for a smooth map of the closed infinite
strip. It does not impose smoothness at the compactified infinite faces;
the native map carrier requires continuity there.

## 3. The lower boundary is exactly the original moving track

Increase the threshold to at least `3`. This places the entire buffered
neck in the autonomous middle because

`[-2,2] ⊆ [1-τ,τ]` whenever `τ ≥ 3`.

On that buffered neck, `s+τ ≥ 1` and `s-τ ≤ 0`, so the left component is
in its positive exact collar and the right component is in its negative
exact collar. The two collar lower branes are the same intermediate
brane: `movingBoundaryClock_chordFinish forward` and
`movingBoundaryClock_chordStart (!forward)` have equal values. This
identity holds for both Boolean directions. The original upper brane is
fixed throughout.

For the full lower boundary, use three regions:

1. If `s ≤ -1`, the constructor is the left translated component.
   Since `s ≤ τ`, `NativeRelativeContinuationMoving.lowerTrack_left`
   identifies its actual lower trace with the round-trip track.
2. If `-1 ≤ s ≤ 1`, the two translated lower traces lie in the same
   intermediate brane. `chartPreglue_neck_mem`, with the lower plane of the
   explicit chart, preserves that brane. `lowerTrack_middle` identifies
   it with the original round-trip lower track at this point.
3. If `1 ≤ s`, the constructor is the right translated component.
   Since `1-τ ≤ s`, `lowerTrack_right` identifies its actual lower trace
   with the round-trip track.

At the upper trace, the exterior pieces already satisfy the same fixed
upper-brane condition, and the same neck theorem with the upper plane
handles the middle. This argument uses the neck-local theorem, whose
hypotheses are satisfied; it does not incorrectly apply a theorem requiring
each moving-boundary component to lie in the intermediate lower brane on
its entire boundary.

`translatedData_exact_middle` independently identifies the coefficients on
the same middle interval. The comparison windows are contained in the
exterior regions for these necks, so the exact component formulas cover
the original windows as required.

## 4. Compactification preserves the complete outer faces

Define the compactified map with the existing
`compactifyStrip U_τ (compactStripShift τ u₁.map)
  (compactStripShift (-τ) u₂.map)`.

`stripMap_compactStripShift` gives the required exterior identities for
the two continuous compactified component maps.
`continuous_compactifyStrip` then gives continuity at every finite point
and both infinite faces from smoothness on the closed band and literal
exterior agreement. No extra compactness, gluing or endpoint-recovery
theorem is needed.

`compactifyStrip_start` and `compactifyStrip_finish`, together with
`lengthShift_start` and `lengthShift_finish`, give the original complete
outer chord paths for every time value. The negative face is the left
component's `atOutput` face and the positive face is the right component's
`atInput` face in the repository's naming convention. Neither face is
replaced by one point.

The lower boundary conditions at the infinite faces follow from
`lowerTrack_chordStart`, `lowerTrack_chordFinish` and the original
component face conditions. Finite boundary points were handled above.
`compactifyStrip_stripParameter` identifies the physical map of this
compactification with the literal chart splice on the closed band.

## 5. One threshold is chosen before the composition pair

For each fixed composition pair, the two generic eventual statements
provide a real lower threshold. Conjoin them, enlarge it to at least `3`,
and take a maximum over the original finite composition-pair carrier.
For the empty carrier, take `3`.

This yields one `τ₀ ≥ 3`, fixed before the choice of a pair, and all
conclusions for every `τ ≥ τ₀`. Only the already assumed finiteness of
the composition carrier is used. It is not replaced with finiteness of
base points, selected examples or a subset of the full chord pairs.

## 6. The relative parameter causes no mismatch

`lowerTrack` depends on the original geometric witnesses, direction and
neck; it has no relative-parameter argument. The extra
`relativeScale τ • c*` occurs in the Hamiltonian of
`translatedData`, as recorded by its exact perturbation and residual
identities. The preglue is allowed to be a nonsolution of `H_{τ,c*}`.
The active original contract explicitly places this addition in the
residual only.

Thus the construction uses the original selected `K₁` and `K₂` solutions
without replacing them by solutions at shifted auxiliary parameters.
The original `c*` is kept. The weighted residual estimate remains a
separate open action; this deduction supplies no estimate for it.

## Integration boundary

The final migration must retain all original suppliers of this action in
the transitive prerequisite sets of its consumers, and archive its entire
original statement and assumptions. The consumers must refer to this same
chart-cut-and-paste map. No statement, status, norm, weight or auxiliary
witness of the remaining frame, residual, inverse, nonlinear or convergence
obligations is strengthened by the deduction.

This is one fewer independent unfinished construction. It is not a proof of
the composition gluing theorem, nor does it discharge any of those analytic
estimates by analogy.
