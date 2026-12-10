# Closed-strip smoothness of the same homotopy corrections

## Proposed direct deductions

The two actions `continuation-homotopies--composition-smooth-recovery` and
`continuation-homotopies--end-breaking-smooth-recovery` are applications of
the existing general boundary regularity theorem to the actual section
already required by their uniform-frame producers. This is a proof-plan
reduction, not a new Lean acceptance claim.

For composition fix the original configuration and physical neck tau.
For an end breaking also fix the displacement sigma selected by its
original correction; use the actual datum H_(tau0+sigma). The existing
Newton deduction supplies the same zero x, in the same regional domain,
from the retained inverse, nonlinear remainder and equation-continuity
inputs. These inputs remain prerequisites at every consumer.

The uniform-frame construction supplies the literal
`ContinuationBreakingFrames.FramedSectionAt` after the original source
and target identifications. It includes the nonzero residual offset,
actual physical principal and zeroth coefficients, full boundary values,
and the original compactified map. Invert the original linear target
identification to read the corrected state as a zero of this section;
no new state or section is chosen.

Apply `FramedSectionAt.zero_smooth_closedStrip_moving` in
`JainFirst/Unconditional/ContinuationSmoothRecovery/Boundary.lean`.
Its proof first obtains the weak equation directly from the completed
zero, then uses interior elliptic regularity and the prescribed
Lagrangian boundary graph to obtain smoothness on R x [0,1]. It does not
assume a native solution, finite energy, a solution centre, a pointwise
physical equation, or the statement being retired.

## Exact original moving-boundary geometry

Write c_tau(s) for
`NativeRelativeContinuationMoving.compactClock forward tau (stripParameter s)`.
The lower graph is exactly

    (s,p) -> (s, planarGaugeMotion W (c_tau(s)) (j(p))),

where j is the original outgoing-profile lower embedding, with the
original compact factor. `contDiff_compactClock_stripParameter` gives
smoothness of the clock. `profile_eq_shear` identifies the same lower
slice, and `lowerTrack_eq_support` and `lowerSlice_isLagrangian` give its
literal range and Lagrangian condition in
`JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean`.

`movingTrackGraph_isSmoothEmbedding` in
`JainFirst/Pairwise/NativeSelectedContinuationZeroChartsMovingTrack.lean`
accepts ANY smooth real clock. Its graph shear retains the first source
coordinate and has inverse with the negative clock. Consequently the
round-trip clock need not be monotone or injective. This is the original
moving boundary, not the unrelated one-way comparison clock.

The unchanged upper embedding is the original fixed upper brane. Its
smooth embedding, range and Lagrangian properties are the retained
cylindrical graph-brane inputs. The form is the same nondegenerate
symplectic product form. The positive original weight implies the
nonnegative weight hypothesis in the boundary theorem.

For end breaking this construction is performed at the SAME sigma from
the correction. No smooth dependence on sigma is required by this
pointwise theorem, and no new displacement interval is introduced.

## Scope and graph substitution

Substitute the three original parents of each smooth-recovery action
(inverse, remainder, and equation continuity) at every consumer. Their
ancestor closure already contains uniform frames and the original
parameter-data construction. Preserve all of these parents and all
conditional predicates verbatim. Later forward-equation and energy
deductions consume this same smooth map.

The other two conclusions in each original action, the boundary
conditions and the complete outer chord paths, follow from the SAME
`FramedSectionAt.full_sides` and `FramedSectionAt.full_ends` fields at the
regional state. These are geometric identities of the original tube,
not extra properties assumed of the unknown solution.

The regularity conclusion is smoothness on the physical closed strip. No smoothness
at the compactified infinite ends, uniform derivative estimate, native
parameter continuity, finite energy, or recovered operator index is
claimed by this application.

Independent original-contract review has checked both exact theorem applications, the original round-trip range identity, the same correction value of sigma, full boundary/end data, and the absence of a native-strip or finite-energy premise. Both retirements are approved as direct deductions; every analytic producer remains Open.
