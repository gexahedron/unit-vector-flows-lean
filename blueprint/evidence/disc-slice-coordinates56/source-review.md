# Independent source review: original disc-face coordinates

Reviewer: `decay_completion`, a separate agent from the authors of the
four implementation files listed below. Date: 2026-12-08.

**Result: source-only PASS, pending compiler, exhaustive axiom-audit and
artifact verification.** This is a review of the mathematical contract and
source construction, not a claim that the declarations have elaborated or
that the blueprint action may yet be marked proved.

## Reviewed source identity

The contract is the complete initial node preserved in
`original-action.json`, action `collar-coverage--disc-slice-coordinates`,
from claim commit `2c6161de7b6db01c68802a427a24fb5e253e2bfa`.
The following SHA256 digests identify the exact reviewed sources, relative
to the repository root:

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscSliceCoordinates/InverseGeometry.lean` | `16eb7210ac95e0a6714f9ca2c88e0e32eada190ed9932dbdf6d18e0c7068b6f2` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Inverse.lean` | `33d1356b72ee4bd87f2abacdc8a62b66a3bb028b967d35a4455483263af48c5e` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Main.lean` | `c61070d97f9abb6fa3dcf9dc5cbd50a4bb3fb1f9340314a97211e24f70d5b5be` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Consumer.lean` | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |

Changes to these sources require the relevant review and hash to be
refreshed. The reviewer authored `Decay.lean` and `Completion.lean` and
does **not** claim independent review of those files. Their independent
review and hashes must be recorded separately.

## Contract and construction findings

1. **Quantifier order and full carrier.** The expanded consumer chooses
   `eta > 0` and `C > 0` before every ordinary stage, every retained ordinary
   marked face, every node, and every scale `0 < epsilon <= 1`; the same
   constants also precede every retained original local-S marked face.
   There is no nonempty-stage premise, compact subfamily of faces,
   bounded-node restriction, or row-dependent physical tolerance.
   `C` is exactly the supplied positive `U.bound`.

2. **Actual inverse construction.** `InverseGeometry` obtains uniform
   ambient image coverage by applying the existing spatial boundary-image
   theorem to the identity brane and full model plane. Its inverse is
   unique in the original tube ball. Continuity follows from the actual
   fibre difference inequality. `Inverse` proves smoothness using the
   original finite formula and its Gram left inverse. These steps do not
   assume the sought smooth coordinate field or a nonlinear PDE inverse.

3. **Same retained data.** The consumer retains the supplied `W`, its
   original weight, frames and measured row, the full original marked
   face, the original same-ended native strip, and the literal compactified
   preglue in both the premise and the estimate. The returned state has
   type `FaceConformalW1p` at that same row and weight. Its region and map
   are `Q.region` and `Q.map` for that row; its value is read through the
   original `Q.sourceEquiv.symm`. No substitute tube or smaller weight is
   selected.

4. **Uniform value estimate and boundary traces.** `Main` chooses
   `eta = min etaO (min etaT (rB / (U.bound + 1)))` and uses
   `r = U.bound * dist(w.map, originalPreglue)`.
   Thus `0 <= r < rB < W.radius`, where `rB` is the already available
   uniform exact-boundary radius. Exact trace membership comes from the
   original native strip's boundary branes and the boundary inverse
   theorem. The final estimate is the supremum norm of the physical
   coordinate **value**, at most `C` times the physical supremum distance.
   Small completed-source norm is neither a premise nor a conclusion.

5. **Original ends, including the empty stage.** `Main` passes both
   `StageWeight` and the same `OriginalLocalPacket` to the ordinary
   end-coordinate theorem, and the original local packet to the local-S
   theorem. This retains the local packet required at the empty ordinary
   stage, which `StageWeight` alone does not cover. First-jet decay with
   a rate strictly greater than the original weight is established for
   each fixed row; its tail radius and derivative constants may depend
   on that row and strip. They do not enter the common physical tolerance
   or value constant.

6. **Completion and literal recovery.** The completion invocation consumes
   the smooth field, exact traces, actual first-jet decay and value bound
   at the same weight. It supplies membership in the original completed
   conformal source and original region, and equality of continuous maps
   on the **whole compactified square**, including the ends. The source
   argument is not limited to pointwise recovery in the open strip.

The only retained assumptions in the expanded contract are the supplied
original `W`, its uniform-frame packet `U`, the original ordinary stage
weight data and the original local packet. This closes the stated
coordinate-construction obligation if the pending verification succeeds;
it does not assert an unconditional proof of the complete Jain conjecture.

## Paper correspondence and remaining verification

No mathematical mismatch requiring a manuscript edit was found in this
coordinate lane. The result is a coordinate ingredient for the geometric
gluing and face description, with weighted membership reduced to the
existing decay/completion machinery. It does not assert a collar theorem,
a corrected solution, a uniform PDE right inverse or compactification.
The separate rooted-building issue and the reported obstruction for a
particular unsubtracted scale-uniform inverse norm do not alter this
action's contract and do not warrant a manuscript edit in this lane.

Fresh compilation with the pinned toolchain and warnings as errors,
recursive standard-three-axiom auditing of every originating declaration
(including private/generated declarations), and verification that the
published evidence belongs to the reviewed sources remain pending.
