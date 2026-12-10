# Paper alignment for the cylindrical continuation energy bound

This is the independent source-level convention and contract review for
`cylindrical-continuation-energy`, based on main
`84fe85a96c4bd38ac53fa432f9518a33a140c968`. It does not by itself certify a
new implementation or compiler run. The implementation and evidence review
will be recorded separately.

## The manuscript argument

The current manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. Its section 3 gives
the continuation energy identity at `eq:continuation-energy`. Section 3.1,
between `eq:planar-collar-area` and the paragraph “Uniform curvature along
the relative homotopies”, supplies the geometric argument: attach the
literal planar collar, retain the compact factor, use fixed full endpoint
paths and caps, and apply the relative area calibration. The collar has
absolute area at most `4B`, where `B` bounds the original graph primitive
on the fixed confinement interval. The bound holds for every nonnegative
neck, including zero and overlapping transition supports.

The subsequent paragraph constructs the relative Hamiltonian from the
same two selected comparison parameters. Its longitudinal curvature
cost is bounded by the sum of the two translated costs. A ball of relative
parameters is fixed before the neck and the solution are chosen. The
argument requires neither bounded neck length nor compactness of the
Hilbert parameter ball. The remaining selection of a regular relative
parameter must take place inside that ball.

## Hamiltonian sign and endpoint names

There is a convention difference between the manuscript and the formal
development. It is an exact sign translation, not a change to the
geometric equation.

The manuscript explicitly sets

\[
\iota_{X_H}\omega=-dH,\qquad
u_s+J(u_t-X_H)=0.
\]

The pinned dependency is TauCeti commit
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, as recorded in
`lake-manifest.json`. Its
`TauCeti/Geometry/Symplectic/Hamiltonian/Manifold.lean` defines
`hamiltonianVectorField` as the inverse flat map applied to the
differential. The theorem `SmoothTwoForm.IsNondegenerate.eval₂_hamiltonianVectorField`
states

\[
\omega(X_f,v)=df(v).
\]

Thus the precise dictionary is `H_Lean = -H_paper`. Nondegeneracy gives
`X_Lean(-H_paper) = X_paper(H_paper)`. The dependency also proves
`SmoothTwoForm.hamiltonianVectorField_neg`. The literal equation in
`JainFirst/Floer/ContinuationCore.lean` uses `u_t - X_Lean(H_Lean)`, so
this dictionary preserves the vector field, solutions, maps, almost
complex structures and energy density. No reversal of the strip or of
the symplectic form is involved.

The same file defines `ContinuationStrip.atOutput` at `chordStart` and
`ContinuationStrip.atInput` at `chordFinish`. Therefore formal `output`
is the negative end and formal `input` is the positive end. In the
manuscript notation `u : x -> y`, these are `x` and `y`, respectively.

`JainFirst/Floer/ContinuationEnergy.lean` defines curvature as the literal
partial longitudinal derivative of the formal Hamiltonian. Its theorem
`ContinuationStrip.density_eq_area_add_derivative_sub_curvature` and
`JainFirst/Floer/ContinuationEnds.lean`, theorem
`ContinuationStrip.energy_eq_of_area_limit`, give

\[
E(u)=A(u)+h^{\rm Lean}_{\rm input}-h^{\rm Lean}_{\rm output}
       -\int\partial_s H_{\rm Lean}.
\]

Substituting the dictionary yields exactly the manuscript formula

\[
E(u)=A(u)-h^{\rm paper}_{+}+h^{\rm paper}_{-}
       +\int\partial_s H_{\rm paper}.
\]

Absolute curvature costs are unchanged by this sign. In the moving
comparison application both retained endpoint Hamiltonians are zero;
`NativeRelativeContinuationMoving.retained_continuationEndIntegral_eq_zero`
proves this for the full endpoint paths. Consequently the convention
translation introduces no additional analytic assumption.

The dictionary also matches the actual constructions, beyond the abstract
equation. `JainFirst/Floer/PlanarGraphContinuation.lean`, theorem
`hamiltonian_directional_derivative`, identifies the literal vertical
shear with the formal Hamiltonian `-primitive`; the paper uses the same
shear with Hamiltonian `F = primitive`. In
`JainFirst/Pairwise/HamiltonianImageContinuationVariation.lean`,
`ContinuationData.perturbHamiltonian` subtracts the perturbation from
the retained Hamiltonian. Accordingly,
`NativeRelativeContinuationMoving.member_hamiltonian` and
`NativeRelativeContinuationMoving.data_hamiltonian` in
`NativeRelativeContinuationMovingData.lean` give the negative of the
paper's auxiliary family and of its gated translated sum when the
retained endpoint Hamiltonian is zero. `translatedData` in
`NativeRelativeContinuationMovingRelative.lean` makes precisely the
same two shifted-parameter substitutions. The sign dictionary thus
preserves the original selected parameters, neck gate, relative scale
and moving-boundary maps. The collar computation uses the literal
`dx ∧ dy` and its primitive directly; no additional convention for
`d^c` enters this argument.

The manuscript has no formalization appendix at the reviewed revision.
A suitable two-sentence insertion immediately after its displayed
Hamiltonian convention is:

> The formal development uses the convention
> \(\iota_{X_K}\omega=dK\), with \(K=-H\); this preserves the vector
> field and the Floer equation. Its endpoint names `input` and `output`
> denote the positive and negative ends, respectively.

This note explains the difference without changing the manuscript's
consistent existing Hamiltonian convention or any existing equation.
The implementation branch includes this clarification. The amended TeX
has SHA-256
`758cf028ab5c24cb5ce316647a2fe988765b21f352e9a12fb5a980108ef182a0`.
It was compiled successfully in three passes using existing TeX caches;
the 54-page PDF has SHA-256
`4d47f98f42866d023c5257a9f643c175faea0c9d89d72be70e590d7fd5964a1f`.
Visual review of the revised convention paragraph on page 8 and the
following page found no clipping, overlap or missing glyphs. The final
build log contains no undefined references, overfull boxes, missing
characters or rerun request. This document-build result is separate from
Lean proof acceptance.

## The degree in the bound

For an original collared class `A_u`, the degree in
`E(u) <= 2*pi*ell(u) + C` is

\[
\ell(u)=\sum_{e\in E}{\tt movingEvaluation}(A_u)(e).
\]

This is the original graph degree evaluation. It is not defined from
area, energy, a newly chosen Maslov lift, or a reference strip. The
definition of `movingEvaluation` is in
`JainFirst/Pairwise/NativeCylindricalBrokenCharacters.lean`: it restricts
the same `cylindricalPolygonDegrees` through `movingClassMap`. Its
restrictions to absolute classes and both relative disc labels are
proved there. The signed total used in the coefficient monomial is
different: `movingExponent = -movingEvaluation`. Accordingly an energy
bound written using the sum of those exponents has coefficient `-2*pi`.

`JainFirst/Unconditional/ContinuationCollaredAreaDegree/Core.lean`
proves `pairArea_eq_two_pi_mul_originalDegree` on closed labelled
classes and `pairArea_sub_eq_two_pi_mul_originalDegree_sub` for classes
with the same complete endpoint boundary. Its theorem
`pairArea_eq_neg_two_pi_mul_originalExponent` records the exponent
sign explicitly. `ActualClasses.lean` and its selected one-way and
relative applications attach this identity to the literal original
collared maps, full endpoint paths, clocks and caps.

Only differences with the same complete ordered endpoints are closed.
For an individual open strip, one must retain the endpoint-dependent
additive constant. An assertion `area(A_u) = 2*pi*ell(u)` for every open
class would be stronger than the proved calibration and is not needed.

## Witness and uniformity requirements for acceptance

For each fixed complete ordered endpoint pair, choose one reference
from the entire nonempty required strip carrier, with its parameter and
neck included. Empty carriers are handled vacuously. The reference
must be chosen before the variable neck, auxiliary parameter and strip;
choosing a new reference at every neck would not establish uniformity.
The equal-end calibration then makes
`area(A_u) - 2*pi*ell(u)` constant over that whole carrier. The
endpoint sewing corrections are fixed by the same full endpoint paths
and endpoint clock values. They belong in the same fixed constant.

The invariant-to-physical bridge must retain the same cap records used
by class stabilization. It is already available in
`JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaBranes.lean`
as `pairArea_polygonClass_eq` and `fixedBoundaryArea_polygonClass_eq`.
`NativeContinuationEndpointInvariantAreaApplication.lean` supplies the
literal invariant capped-class area minus original physical strip-plus-
collar area converging to zero. The generic cap lemmas allow these
properties to be applied to the same retained records; unrelated
existential witnesses may not be silently identified.

The scalar energy assembly must use the actual continuation area
identity. A supplied final energy bound, a supplied degree-area limit,
or a replacement native strip is not an acceptable hypothesis. The
collar estimate and the pre-existing analytic correction bound then
produce the claimed inequality at the original degree and on the
original maps.

The same retained endpoint carriers are finite by
`JainFirst/Unconditional/CylindricalAlignedMembers/Chords.lean`,
theorems `retainedData_outgoing_chords_finite` and
`retainedData_incoming_chords_finite` (the latter at a proper stage
`edge` not in `s`). They read finiteness from the original `EndMembers`
and preserve complete chord paths. A finite maximum over both endpoint
carriers and both directions, and then over the finite required graph
comparison problems if needed by the final interface, gives one
allowance before those choices. There must be no new finiteness
assumption on a solution space.

The accepted parameter domain must include all `T >= 0`, both moving
directions, the original one-way selected comparison strips, and every
relative parameter in the prechosen ball. No identity at an extra finite
comparison face is needed: current main's chosen homotopy has the
identity at zero and the same selected comparisons at the broken end.
This follows the corrected contract in
`blueprint/evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md`.
