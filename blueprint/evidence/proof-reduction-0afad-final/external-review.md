# External reuse and original-carrier review, 11 December 2026

## Scope and accounting

This is a source review supporting the current simplification work. It adds no
formalization credit and changes no active blueprint record. The starting active
ledger has 607 proved, 62 open and one conditional action. Earlier accepted
reductions and imported helpers are not counted again.

The main comparison is with the earlier
[external review](../proof-reduction-980c/external-reuse-review.md)
and [shared jet adapter review](../proof-reduction-980c/shared-jet-adapter-review.md).
The additional PaperLib candidates below were checked at their actual theorem
signatures, rather than inferred from module names.

## Reproducible external versions

The inspected checkout of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181)
is revision `7308d778fb017668cbed66cd6ebb2cd693f6d181`, the same revision inspected
in the preceding reduction review. Its Lean toolchain is `v4.36.0` and its mathlib
pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, both matching this project. Its
TauCeti pin is `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, whereas this project pins
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. It also declares cslib dependencies.
Thus a matching Lean version does not make an arbitrary PaperLib import a
verified drop-in import.

No fresh external compilation or recursive axiom audit was performed in this
review. In particular, PaperLib permits `@[megatheorem]` declarations backed by
private axioms. Source inspection without `sorry` is insufficient for this
project's required recursive Std3 audit. The source contracts below are useful
for accepting or rejecting candidates, but are not import-acceptance receipts.

## Additional candidates and exact reasons for rejection

### A general-looking Arnold-conjecture module is not a continuation package

[ArnoldConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/SymplecticFloer/ArnoldConjecture.lean)
provides definitions of Hamiltonian diffeomorphisms, finiteness of nondegenerate
fixed points on a compact manifold, autonomous Morse bounds, and sphere examples.
The relevant public heads include
`SmoothTwoForm.IsNondegenerate.totalBettiNumber_le_encard_fixedPoints_of_isMorse`
and `totalBettiNumber_le_encard_fixedPoints_sphere_two_autonomous`.

These are fixed-point or autonomous Morse statements. They do not provide
compactification of Lagrangian continuation strips, local gluing surjectivity,
weighted boundary identities, or a chain homotopy on the original complete chord
carriers. Applying a sphere fixed-point theorem to the present pairs would require
a new geometric reduction, not a bookkeeping adapter. No active action is
discharged by these signatures.

### The Lagrangian neighborhood theorem is genuinely local

[LagrangianNeighborhood.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/Symplectic/LagrangianNeighborhood.lean)
contains
`SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_cotangentBundle`.
For a smooth Lagrangian map `i : L → M` and injective derivative at one point
`x₀`, it produces a partial diffeomorphism from a neighborhood of `(x₀,0)` in the
cotangent bundle, identifies the zero section with `i` near `x₀`, and pulls the
symplectic form back to the canonical cotangent form.

This does not produce the present neck-uniform tube, the prescribed original
weighted coordinates, or uniform derivative estimates over a varying family.
The project already has boundary-compatible charts and tubes for its original
carriers. Replacing them by this local theorem would preserve the expensive
uniform and coordinate-comparison obligations and add another interface.

### Rabinowitz existence has different geometry and quantifiers

[LagrangianRabinowitz.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/SymplecticFloer/LagrangianRabinowitz.lean)
proves `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne`. Its inputs are a
perturbation in `planarMagneticPerturbations` and two distinct points in the
Euclidean plane; the conclusion is a positive critical point of the specified
cotangent Rabinowitz functional between their fibres.

This is not a non-displaceability or continuation-invariance theorem for the
monotone vertex/stage pairs in products of spheres. An adapter would have to prove
the missing geometric reduction and transfer the original coefficients and
indices. The theorem does not eliminate any current continuation action.

### Abstract Fredholm Maslov theory does not attach the actual state operator

[FredholmMaslov.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/Spectral/SpectralFlow/FredholmMaslov.lean)
develops Maslov indices for paths in a Fredholm Lagrangian Grassmannian, including
chart independence, concatenation and homotopy properties. Those are useful
abstract results. The active `cylindrical-comparison--actual-index-attachment`
action instead identifies the index of the literal retained weighted
fixed-parameter state operator with the geometric Maslov character on the literal
original collared class. Abstract Maslov invariance does not establish that
identification or preserve the chosen operator by itself.

### New-looking neck and compactness modules cover different or completed work

[ManifoldNeck.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean)
has `DarbouxAtlas.exists_manifold_neck_oscillation`,
`DarbouxAtlas.exists_contMDiffOn_extend_puncture` and
`DarbouxAtlas.exists_sphere_compactification_of_plane`. They concern a fixed
almost complex structure, ordinary pseudoholomorphic annuli or punctured discs,
and an existing finite Darboux atlas. The neck estimate traps the image in one
chart and bounds oscillation by a constant times the square root of the total
annular energy.

[DarbouxCompactness.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/SymplecticFloer/DarbouxCompactness.lean)
likewise treats curves on open subsets of the complex plane. These modules do not
handle the original moving Lagrangian boundaries, the variable domain-dependent
equation, positive weighted norms, or coefficient classes. The project's local
extraction and removal actions are already proved with those readbacks. No
remaining gluing-chart or global boundary-topology action follows from the
external interior statements.

The public derivative convergence in
[CurveRegularity.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Geometry/SymplecticFloer/CurveRegularity.lean),
`tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn`, gives
local `L²` convergence of first derivatives for a fixed equation on an open
domain. The remaining composition and end-breaking jet actions require all
within-chart derivatives at the actual closed strip, for varying physical data.
The stronger native `ContinuationJets/C0Smooth.lean` theorem is still the better
donor; its missing frozen-parameter and product-boundary adapter is documented
in the preceding review and is not silently declared finished here.

### The external Jain declaration assumes Jain's conjecture

[UnitVectorFlow.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean)
contains the explicit declaration
`Graph.JainUnitVectorFlowConjecture.exists_isUnitVectorFlow`
with a first argument `hJ : JainUnitVectorFlowConjecture`. Its conclusion obtains
a dimension-three unit-vector flow on a finite bridgeless graph from that
assumption. The same file has legitimate bridge obstructions, isomorphism
invariance, even-graph cases and small examples. It does not prove the conjecture
needed at the project endpoint.

The earlier audit's additional rejections remain applicable: one-manifold
classification does not supply the required proper-ray and tail data; TauCeti's
unweighted periodic-cylinder gluing does not supply the original weighted
Lagrangian-strip gluing charts; an algebraic Morse–Floer interface assuming
cancellation does not prove geometric cancellation. Those are not fresh
reductions in this review.

## A precise internal reduction candidate: fixed-index continuation energy

The cylindrical part has a short valid mathematical deduction from the existing
geometry once the still-open actual index attachment is supplied.

1. `ContinuationCollaredMaslov/NativeSections.lean` gives
   `originalCollaredNativeSections_lower` and `_upper`. They are exactly the
   tangent-plane readbacks required by
   `CrossBlock/Energy/FactorReductionFinal.lean:pairDiscMonotone_of_factors'`.
2. `NativeCylindricalFactorContracts.lean` supplies
   `movedLower_existingFactorMaslovArea` and
   `remaining_existingFactorMaslovArea` on the same original embeddings.
3. `CrossBlock/Energy/PairMonotoneDiscs.lean:pairMonotone_of_pairDiscMonotone`
   therefore gives `pairArea B = π * C.maslov B` for every closed class of that
   original pair, not merely an ordinary or trine surrogate.
4. `ContinuationCollaredMaslov/ClosedDifference.lean` constructs the closed
   difference of actual collars with the same full ordered ends and end clocks.
   The proposed actual-index attachment identifies its Maslov index with the
   difference of actual state-operator indices. On a fixed-index fibre this
   difference is zero, so the collared areas agree.
5. `CylindricalContinuationEnergy/PhysicalAreaSelected.lean` and
   `PhysicalAreaRelative.lean` already bound physical energy by this actual
   collared area plus one uniform allowance on the prescribed auxiliary balls;
   the relative result is uniform in every nonnegative neck.
6. Choose one reference element in each nonempty fixed-index, fixed-end fibre.
   Empty fibres are vacuous. The common area and the allowance bound every
   element of the full fibre. `CylindricalContinuationEnergy/Core.lean` contains
   `exists_energy_bound_of_area_calibration` and
   `exists_uniform_energy_bound_of_finite_fibres` for this numerical argument.
   Finiteness is needed only for the full endpoint index set, not for the
   solution set one is trying to prove finite.

This argument never identifies an absolute Fredholm index with twice the degree,
never replaces the original collar by coefficient labels, and never starts with
an energy sublevel. The same reasoning applies to either comparison direction
and to either relative order, provided the actual index attachment retains the
same full carrier and original choices.

There is a material obstacle to claiming that this alone retires the **entire**
active fixed-index-energy action. `NativeSelectedContinuationRegularityPaper.lean`
has eight compact constructors as well as `selectedMoving`. The compact
constructors retain general Hamiltonian chord paths. The actual compact
class-area readback theorem
`ContinuationStrip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian_add_curvature`
in `HamiltonianImageContinuationClassArea.lean` requires **constant** end paths,
as does `ContinuationNativeCappedClass.lean:ContinuationStrip.exists_capped_representatives`.
The compact physical data are not generally zero-Hamiltonian data.

`ContinuationNativeClassBoundary.lean:ContinuationStrip.boundary_polygonClass_eq`
does handle identical nonconstant end paths, and
`LabelledDeterminantMaslov.lean:area_sub_eq_pi_mul_closedDeterminantMaslov` gives
the algebraic closed-class area formula. Neither alone identifies that character
with the difference of the two improper physical area integrals. The generic
uniform allowance in
`ContinuationData/ConsumerFit.lean:uniform_energy_bound_on_ball_of_admissible`
also requires the geometric area limit as an input.

Consequently this review endorses the cylindrical deduction, but does **not**
certify a full nine-constructor Lean retirement. A compact nonconstant-end
area-difference adapter, or an exact existing theorem providing it, must be
identified before such a retirement is counted. Narrowing the carrier or
including this new geometric assertion in the numerical calibration hypothesis
would not be a completed reduction.

## Primary-source conventions and one bibliographic update

The current manuscript's explicit Hamiltonian sign convention, use of full
Hamiltonian chords, rigid strips modulo translations, fixed-parameter Fredholm
indices and stated input/output orientation are the right way to prevent
convention ambiguity. Primary references use both homological and cohomological
orientations; changing the input end requires transposing the operators and
adapting all compositions, not merely renaming the generators. The prior review
already records this comparison with Wehrheim–Woodward and
Barraud–Damian–Humilière–Oancea. No new terminology change is justified merely
because a library uses a different orientation.

[Salamon's publications page](https://people.math.ethz.ch/~salamon/publications.html)
links a [10 December 2024 erratum](https://people.math.ethz.ch/~salamon/PREPRINTS/trans-err.pdf)
to Floer–Hofer–Salamon, *Transversality in elliptic Morse theory for the symplectic
action*. It corrects a matrix equation and a choice in the proof of Lemma 6.5
(published page 277). It supplies the corrected argument and preserves that
conclusion. It does not change the injective-point statement in Section 4.
Reference the erratum if using that matrix lemma; it provides no basis to reopen
the already accepted original transversality action. The author page lists the article as Duke Mathematical Journal 80 (1996),
251–292. However, [coauthor Hofer's official IAS publications list](https://www.ias.edu/sites/default/files/2025-04-17_hofer_Publicationlist_0.pdf),
item 50, records volume 80, number 1 (1995), 251–292, and the
[Warwick institutional record](https://wrap.warwick.ac.uk/id/eprint/19260/)
records October 1995. The current manuscript cites Sections 4–5, not Lemma 6.5.
Retain its existing `FHS95` label and 1995 bibliography; neither a year change
nor an erratum insertion is justified for those citations.

The related primary sources consulted are the
[FHS author preprint](https://people.math.ethz.ch/~salamon/PREPRINTS/trans.pdf),
[Salamon's Floer lectures](https://people.math.ethz.ch/~salamon/PREPRINTS/floer.pdf),
[Wehrheim–Woodward's Floer field theory manuscript](https://math.berkeley.edu/~katrin/papers/fall.pdf)
and [Barraud–Damian–Humilière–Oancea's DG Floer manuscript](https://webusers.imj-prg.fr/~vincent.humiliere/papers/dgfloer2.pdf).


## Review of the touched contraction and curvature passages

The phase convention is explicitly introduced as a continuous linear functional
whose kernel fixes the autonomous translation. “Phase slice” is acceptable here
because the term is defined before use; “slice” and “phase condition” are the
standard gluing terms. For composition the functional is zero and the source is
the entire correction space. At a homotopy end breaking the real homotopy
displacement is an additional source variable, while the autonomous translation
is fixed by the phase functional. These two roles must remain distinct.

“Uniform curvature allowance” describes the stated integral bound. In the
paper's convention the perturbation has only an `H dt` Hamiltonian connection
term, so the scalar curvature is explicitly `κ_H = ∂_s H`. Differentiation for
this estimate fixes the neck parameter; no neck derivatives of the cutoff
multipliers appear. The `0 ≤ T ≤ 1` compact-family statement concerns the neck
parameter with the two selected members fixed. A bounded ball in the auxiliary
Hilbert space is not asserted to be compact; its contribution is controlled by
the separate affine norm bound. This distinction is correct and should be
preserved.

The contraction argument already explains the nonstandard identification choices
in prose: the local source isomorphisms are continuous in operator norm after
embedding in a fixed weighted first-jet space, the full equation is jointly
continuous on a ball containing the actual corrected states, and a continuous
right inverse is not needed. Merely saying that the equation is continuous on
some ball at zero would be insufficient; the current explicit interior-ball
qualification is necessary. For the physical conclusion, continuity of corrected
abstract zeros still has to be transported through the actual tube and boundary
shear to the whole compactified square. The two open homotopy native-continuity
actions are therefore being assessed by those literal readbacks, not by analogy
with the abstract contraction proof.
