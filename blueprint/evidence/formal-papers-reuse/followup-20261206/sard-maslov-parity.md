# Additional PaperLib candidates: Sard, Maslov and parity

Date: 2026-12-06. Source comparison against formal-papers revision
`642cfe616ff9cac7357068d0bb3f4043ef4a7be6` and the current native proof route.
These are source-fit decisions, not local build/recursive-axiom certification
of the unimported PaperLib modules. Independent review is in `referee.md`.

## Finite-dimensional Sard

The proposed `ContMDiff.isNullSet_not_isRegularValue_param` and
`ContMDiff.dense_isRegularValue_param` in
`PaperLib/Geometry/Manifold/ParametricTransversality.lean:159,197` assume all
three real normed spaces (parameter, state, target) finite-dimensional
(lines 39–42), smoothness on an open product and an onto joint derivative
at every zero. `Manifold.isNullSet_not_isRegularValue_parametricSliceMap`
and its dense version in `Transversality/MeasureSard.lean:216,234` give the
manifold equivalent; their model spaces are likewise finite-dimensional
(lines 116–127). They do not prove that the actual admissible Hamiltonian
variations span a native cokernel.

The selected proof already has `JainFirst.ae_isRegularParameterOn_of_fredholm`
(`ParametricTransversality.lean:105`) for Banach state/target and finite
parameters, and `residual_isRegularParameterOn_of_fredholm` (135) for Banach
parameters. Both need the actual state Fredholm and total onto derivative,
only at the designated zeros. `dense_residual_forall` (197) selects a common
parameter for countably many conditions. Their proof uses the exact
parameter readback from the same universal zero chart. For the relative
homotopy family the geometric parameter belongs to the state block and the
perturbation is the selection parameter; boundary/support conditions must
be built into this same family before applying either API.

Thus an LS-plus-finite-Sard reconstruction would redo an already available
intermediate step. The actionable reuse is to feed the original joint
section, actual Fredholm/onto witnesses and relative faces to these existing
native theorems. The new finite Hamiltonian derivative adapter supplies one
literal algebraic attachment; it does not identify an arbitrary geometric
homotopy derivative or solve its global selection hypotheses.

## Two different upstream Maslov indices

`SpectralFlow.maslovIndex` in
`PaperLib/Analysis/Spectral/SpectralFlow/FredholmMaslov.lean:695` concerns a
path in the Fredholm Lagrangian Grassmannian of one symplectic Banach space
relative to a fixed Lagrangian. Its interval-additivity theorem (919) and
fixed-endpoint homotopy theorem (1000) preserve that supplied path. Neither
identifies this integer with our weighted strip operator index or a capped
relative class.

`Symplectic.lagrangianMaslovIndex` in
`PaperLib/Geometry/SymplecticContact/MaslovClass.lean:365` is the winding
degree of the Gauss phase along a loop in a Lagrangian globally immersed in
one finite-dimensional Hermitian vector space. Its homotopy and concatenation
proofs reuse `Circle.degree_eq_of_homotopy` and `Circle.degree_trans`.

The native consumer `cylindrical-continuation-energy--collared-maslov` concerns
the SAME actual collared and capped relative class. Its character
`cylindricalTraceRelativeMaslov` (`NativeCylindricalTraceMaslovCore.lean:215`)
is a homomorphism on relative H₂, built from the actual determinant-square
bundle over ℂ×S²×S². `cylindricalTraceFactorSphere_periods`
(`NativeCylindricalTraceMonotonicity.lean:76`) proves that an absolute factor
sphere maps to a relative class with Maslov value 4. Boundary-loop data alone
therefore omits a nonzero sphere contribution; the two definitions cannot
be silently interchanged.

The original determinant-ray extension invariance and incoming-pair
naturality are already `cylindricalTraceRelativeMaslov_eq_of_determinantRays`
and `cylindricalTraceRelativeMaslov_incoming`
(`NativeCylindricalTraceMaslov.lean:33,62`). The open step is applying the
native class/determinant geometry to the constructed capped map. A new
comparison via spectral flow or a global flat Gauss map first needs precisely
specified bundle trivializations, endpoint/capping data and an index/class
identification. None of the proposed homotopy/additivity declarations
supplies that bridge or shortens the existing selected intermediate step.
This does not rule out these APIs for a different future proof route.

## Boundary parity

The pasted report itself withdraws the proposed parity import: the native
`stableBoundaryParity_of_gluing` in `JainFirst/Floer/V2/Bubbling.lean:131`
already uses TauCeti's boundary-parity theorem. This is an existing reuse,
not an additional compactification construction. No duplicate wrapper was
added.
