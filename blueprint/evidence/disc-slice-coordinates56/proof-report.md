# Recovering the original weighted disc-face coordinates

## Result and original obligation

The original action `collar-coverage--disc-slice-coordinates` now has a
freshly compiled proof and independent contract and audit reviews at
source `cc8ec0f35701915c9795da2633935cfa0233fdfa`. This report records the
mathematical result; it does not assert that blueprint promotion or final
publication has already occurred. The complete original obligation is
preserved in [original-action.json](original-action.json).

The public theorem
`JainFirst.Unconditional.DiscSliceCoordinates.retained_joint_coordinates_original_contract`
constructs one positive physical-distance tolerance η and one positive
constant C before every ordinary stage, original retained face, attaching
node, and scale `0 < ε ≤ 1`, and before every original local-S face.
For every same-ended native strip w with
`dist w.map originalPreglue < η`, it produces a state b in that row's
actual `FaceConformalW1p` source satisfying

```text
b ∈ Q.region
Q.map b = w.map
‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖
  ≤ C * dist w.map originalPreglue.
```

Here Q is the literal `W.ordinaryMeasured` or `W.trineMeasured` section
of the supplied W. The source retains the same boundary planes, weight δ,
node, and scale. The statement covers the empty ordinary stage and the
complete original local-S carrier. The distance is between the actual
continuous maps on the compactified square. The main theorem supplies
`C = U.bound`; the consumer makes its positivity and quantifier order
explicit. See [compiled-contract-review.md](compiled-contract-review.md).

## Actual assumptions

The result is relative to the retained native geometry and the following
existing inputs, exactly as they occur in the compiled theorem.

| Input | Meaning in this result |
| --- | --- |
| `W : RetainedJointOriginalDiscW P δ` | The already selected ordinary and local-S tubes and sections, with their original preglues, complete carriers, full ends, and shared positive tube radius. This theorem uses that same selection. |
| `U : RetainedJointOriginalUniformFrames W` | The previously constructed physical frame/coefficient packet and uniform fibre difference bounds on W. This supplies a positive common radius and value bound, not a weighted PDE right inverse. |
| `hw : StageWeight G φ P δ` | The original positive analysis weight, the retained height-stage admissibility/Fredholm inputs, and the final-stage chordlessness implication. This predicate alone does not cover the empty stage. |
| `hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL` | The complete original local packet, including its regularity, index, finiteness, source-gluing, and coefficient data. Its original end estimates provide the local-S and empty-stage cases at the same δ. |

No additional hypothesis assumes a coordinate field, completed-source
membership, a small source norm, a disc collar, or a uniform PDE right
inverse. The proof uses existing end-decay estimates with decay rate
strictly larger than δ. It introduces no new analytic axiom.

## Mathematical construction and reduction to existing theory

1. **Construct actual smooth inverse coordinates.** The existing compact
   plane-image theorem, applied in the full ambient fibre, and U's
   original difference estimates give a single physical inverse tolerance
   across all retained rows. The chosen field lies in the same original
   tube, recovers w pointwise, and satisfies the common value estimate.
   Original finite-feature and Gram-inverse formulas prove its smoothness,
   including smoothness within the closed strip.

2. **Recover the exact boundary traces.** The already accepted
   `DiscFaceBoundaryTraces` theorem supplies a common radius rB. Choosing
   `η = min ηO (min ηT (rB / (U.bound + 1)))` ensures that the recovered
   field has radius `r = U.bound * physicalDistance < rB < W.radius`.
   The native strip's original boundary conditions then give membership
   in the original trace planes through the exact trace iff theorem.

3. **Prove decay of the actual first jets.** Each literal preglue equals
   its original full chord on both complete tails. The same-ended strip's
   original end estimates therefore give exponential decay of the
   ambient difference and its first derivative. On sufficiently late
   tails, the original finite-feature inverse agrees with the recovered
   coordinate field by injectivity of that same tube. Its chain estimate
   transfers decay to the field and its first derivatives.

4. **Enter the actual completion.** The existing theorem
   `SpatialStripDecayingState.exists_regional_state_of_exp_decay` turns
   smoothness, exact traces, and decay above δ into membership in the
   original weighted source. The original `Q.sourceEquiv` transports the
   state to the conformal completion. The original smooth representative
   theorem proves equality of the whole compactified map, and the value
   reader gives the stated supremum bound.

This reduces the new paper-side coordinate obligation to existing
finite-dimensional inverse geometry, original Floer end decay, exact
trace recovery, and the established weighted completion theorem. The new
files supply their application to the same retained disc-face data.

## What is uniform, and what is only membership

The physical tolerance and the coordinate-value constant are uniform
over the complete carriers, nodes, and stated scale interval. Derivative
constants and tail cutoffs may depend on the fixed row and strip; they
establish integrability in the original completed source. No smallness
estimate for the full weighted or conformal source norm is proved or
needed. Thus value-small coordinates are obtained without treating
weighted-source-norm smallness as an assumption. Passing from those
coordinates to a Newton correction or uniqueness requires further
estimates and remains downstream.

## Paper correspondence and independent issues

No mismatch with the preserved action or its paper-side obligation was
found. This supplies a coordinate/completed-source ingredient for the
geometric gluing boundary description around `eq:pair-square` in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. It does not
complete that gluing argument or the entire proof of Jain's conjecture.
No manuscript edit is required for this ingredient.

Two separately recorded issues remain outside this result. The
[coordination record](../../coordination.md) describes the rooted-building
encoding defect and its separately owned repair: the old convergence
encoding could allow distinct re-rooted buildings to represent the same
geometric degeneration, obstructing the corresponding arbitrary-building
acceptance claims. This coordinate proof neither uses those acceptance
claims nor repairs that encoding.

The repository also records
`DiscSpliceCutoff.ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face`
in
`JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean`.
Its stated obstruction concerns a scale-uniform right-inverse bound in
the particular existing unsubtracted conformal norm; it does not assert
non-surjectivity. This report does not independently certify that separate
theorem's compilation. The present value estimate and fixed-row completed
membership do not assert the obstructed uniform inverse estimate. Neither
issue by itself establishes a defect in the manuscript's geometric
gluing statement.

## Verification and next dependency

[Scoped CI run 48162644482](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48162644482),
attempt 1, freshly checked all eight owned roots with Lean 4.36.0 and
warnings as errors. The source head is `cc8ec0f35701915c9795da2633935cfa0233fdfa`;
the tested integration commit is
`a4c2a140b8aa08f1e39e5627c024edc0bf956570`. The exhaustive audit covers
**7 implementation origins, 67 declarations, 43 private declarations,
and 15 required public heads**, with only `propext`, `Classical.choice`,
and `Quot.sound` as recursive axioms.

The `cache_setup_review` agent separately verified artifact/API identity,
exact source and fresh outputs. The `decay_completion` agent independently
reviewed the audit source and complete transcript; see
[audit-transcript-review.md](audit-transcript-review.md) and its
[machine-readable record](audit-transcript-review.json). The present
author reviewed the peer-written decay, completion, end-coordinate, and
main proofs and their contract fit, while disclosing authorship of
InverseGeometry, Inverse, Consumer, and Audit. Those files received the
complementary peer review. Exact hashes and acceptance boundaries are in
[compiled-contract-review.md](compiled-contract-review.md).

The direct downstream action is
`collar-coverage--disc-slice-closeness`, still open in the reviewed
metadata. It combines retained node/scale normalization, whole-map
preglue closeness, this coordinate theorem, and the original residual
identity to obtain normalized zero states whose values tend to zero.
Normalization remains a separate prerequisite; Quadradot holds the
preglue-closeness lane. This report neither claims those actions nor
marks them complete. Value-based uniqueness, collar coverage, and the
remaining compactification arguments follow only after their own inputs
are proved and reviewed.
