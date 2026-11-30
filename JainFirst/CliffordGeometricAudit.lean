module

public import JainFirst.CliffordGeometricClosedOpen

/-!
# SMC3: geometric incidence and completed total-module audit

The commands below print every public definition/theorem added by SMC3, its exact type,
and its dependency axioms, including the public scalar structures used in exported types.
The output belongs in
`.lake/scratch_SMC3/CliffordGeometricAudit.txt`.

## Proved without geometric-operation hypotheses

* The actual hemisphere disc has a unique interior preimage of its own pole, no
  preimage of any other pole divisor, multiplicity one and nonzero pole derivative.
* The two-mark quotient is exactly simultaneous holomorphic reparametrization.
  Forgetting the pole mark is a homeomorphism to the integrated boundary-marked quotient
  in the dual class. Every other constrained quotient is empty. Every evaluation fibre
  is finite. Its cardinal is one in the dual class and zero in the others.
* Class by class, the actual interior-fibre cardinal equals the boundary-fibre cardinal
  times the complex-oriented relative intersection number. The universally weighted
  incidence count equals `universalDivisorDiscCount`, hence the dual hemisphere weight;
  its Jacobian class is the Laurent coordinate. Summing gives the integrated potential.
* `hemisphereDisc_moduli` gives the actual regular Sobolev operator in covering charts.
  In those charts, its augmentation by the actual section evaluation and the nonzero
  mark derivative is surjective. The degree of constrained evaluation is the integrated
  degree one, with orientation pulled back along forgetting the unique mark.
* The actual off-diagonal total differential of any periodic complex is square zero.
  Its square-zero homology is canonically the product of the categorical cohomology
  groups in the two parities, with the expected formula on cycle classes.
* The existing A-infinity category's own Hom complex has a canonical total chain
  equivalence to its original Hom module, given by addition of its two graded pieces.
  `aInfinityTotalEquiv_comm` proves the chain law for the actual unary differential;
  `aInfinityTotalHomologyEquiv` gives its induced actual total cohomology equivalence.

## Precise open inputs of the conditional declarations

`divisorDiscFormula_of_interiorInsertions` assumes a supplied map CO and, for EVERY
pole divisor d=(i,b),

  CO(pointClass q i) = mk(interiorDivisorDiscCount q p d).

The right side is now the proved finite incidence count of the actual two-mark quotient.
The premise compares an independently constructed closed-open operation to that count;
it is not inferred merely by defining the count. This is the residual divisor-operation
comparison. No independently constructed geometric closed-open operation is supplied here.

The completion theorems retain:

1. The actual Laurent periodic complex C and its K-linear map co from the stipulated
   `SphereQuantumPresentation q` to H^0(C).
2. `identify : H^0(C) ≃ₗ[S] LaurentJacobian q`, with S the Laurent coefficient algebra.
3. `hOdd : Subsingleton (H^1(C))`, for the UNIVERSAL complex, not its critical fibre.
4. `COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q` and
   `hAlg : ∀ a, identify (co a) = COJac a`. This is algebra compatibility of the actual
   map, including its unit and scalar law. Values on point classes alone do not imply it.
5. `hNorm : CliffordLengthZeroNormalization q C co identify`, which explicitly says that
   point class i maps to Laurent coordinate i. In the final theorem this is DISCHARGED
   from the precise `hInsertion` equality above, using the proved incidence identity.

`completed_odd_subsingleton` only retains C and hOdd; flat completion is already proved.
`completedTotalIdentification` only retains C, identify and hOdd. The normalized canonical
completed total map requires items 1-5, unit roots and characteristic two. The total target
and its normalized-map equation are constructed; neither is an extra hypothesis.

For a separately supplied actual total differential module M, the transport theorem also
retains its compatible K and completion-ring module structures and:

6. `d : End_R M`, its square-zero proof hd, and a linear CHAIN EQUIVALENCE
   `E : PeriodicTotal (completedTorusComplex roots C) ≃ₗ[R] M`, where
   `E ∘ periodicTotalDifferential = d ∘ E` is hE.
7. The actual K-linear map `actualCO : SphereQuantumPresentation q →ₗ[K] H(d)` and
   `hActual : ∀ a, actualCO a = H(E) (completedTotalClosedOpen roots C co a)`.
   Here H(E) is the actual induced square-zero homology equivalence, not an arbitrary
   target homology identification. For the category's own Hom complex, E and hE are
   supplied canonically by `aInfinityTotalEquiv` and `aInfinityTotalEquiv_comm`.
   Comparing the periodic coefficient extension to that actual Hom complex remains
   part of the geometric base-change comparison.

The main theorem `geometricCompletedTotalComparison_of_interiorInsertions` retains
items 1-4, the actual-interior-count equality hInsertion, and items 6-7. It proves both
`actualCO = target ∘ completedQuantumJacobianEquiv` and bijectivity. The target is the
CONSTRUCTED `transportedCompletedTarget`; neither hModel nor bijectivity is assumed.

The general coefficient assumptions are a field K of characteristic two, finitely many
factors, units roots and `∀ i, roots_i^2 = q_i`. These are algebraic data, not open geometric
claims. In the Sobolev statement, p is a nonnegative real with 2 < p and the standard
`Fact (1 ≤ (p : ℝ≥0∞))` instance. The latter follows from 2 < p. No Hessian or reducedness
hypothesis appears.

The degree theorem has the same explicit orientation inputs as the integrated
`hemisphereEvaluation_degree`: a finite-dimensional real model E, a charted-space
structure on the torus, `o : HomologicalOrientation (Fin n → Circle) E n`, and
`hdim : finrank ℝ E = n`. It transports that orientation and does not construct o.
The general linear lemma assumes surjectivity of D and a nonzero complex mark derivative;
both are discharged in `hemisphere_poleInsertion_linear_regular`. Class and insertion
conditions hu and hz there specify which actual disc and pole preimage are under study.
The A-infinity total lemmas apply to any supplied existing `AInfinityCategory`; they do
not construct the geometric category or assume any new comparison as a structure field.

## Precise limits and remaining estimates

This does not prove the full geometric Smith Proposition C.7. The following estimates
are NEW Lean lines after the applicable weighted pearl/cochain and gluing foundations:

* Actual torus differential/Koszul comparison, the resulting S-linear identification and
  universal odd vanishing, and algebra compatibility: 400-900 (unchanged from SMC2).
  No actual torus complex is manufactured by renaming the algebraic Koszul model.
* Comparison of the actual closed-open divisor operation with the computed constrained
  quotient: 80-250. The finite incidence formula, its topology, degree and its linear
  regularity are proved. A theorem about the nonlinear moving-mark evaluation on the
  entire W1p map space is not asserted; the regularity theorem concerns its displayed
  linear incidence operator. The operation comparison must use a valid smooth-moduli
  or higher-regularity construction and its auxiliary-data comparison.
* Comparing the actual completed cochains/map with canonical coefficient extension,
  i.e. its periodic comparison and hActual: 20-80 once C and co are fixed. The purely algebraic
  periodic-to-total homology construction and normalized-map transport are DONE.
  The category's own Hom complex has a canonical E and chain law as well.
  If M is defined as the canonical total module, E is the identity and this reduces
  to the defining equality for the map.
* A quantum algebra defined by actual sphere counts, with its polynomial presentation,
  is still separate from the stipulated source here: 500-1200 after its foundations.
* The actual Smith Theta, square and all associated-graded comparisons are untouched
  by this card and remain the earlier SMC inputs.

No estimate counts the unresolved general analytic foundations as already implemented.
Source for the geometric target and divisor computation:
https://arxiv.org/html/2308.03438v4#A3.SS3 .
-/

-- CliffordInteriorDivisor
#check JainFirst.CliffordClosedOpen.poleInsertion_class_eq
#check JainFirst.CliffordClosedOpen.existsUnique_poleInsertion
#check JainFirst.CliffordClosedOpen.poleInsertion_multiplicity
#check JainFirst.CliffordClosedOpen.poleInsertion_deriv_ne_zero
#check JainFirst.CliffordClosedOpen.InteriorDivisorDiscs
#check JainFirst.CliffordClosedOpen.InteriorDivisorReparametrization
#check JainFirst.CliffordClosedOpen.InteriorDivisorDiscs.class_eq
#check JainFirst.CliffordClosedOpen.interiorDivisorReparametrization_iff
#check JainFirst.CliffordClosedOpen.interiorDivisorSetoid
#check JainFirst.CliffordClosedOpen.InteriorDivisorModuli
#check JainFirst.CliffordClosedOpen.InteriorDivisorModuli.mk
#check JainFirst.CliffordClosedOpen.InteriorDivisorModuli.mk_eq_mk_iff
#check JainFirst.CliffordClosedOpen.forgetInteriorDivisor
#check JainFirst.CliffordClosedOpen.interiorDivisorEvaluation
#check JainFirst.CliffordClosedOpen.interiorDivisorEvaluation_mk
#check JainFirst.CliffordClosedOpen.forgetInteriorDivisor_injective
#check JainFirst.CliffordClosedOpen.forgetInteriorDivisor_surjective
#check JainFirst.CliffordClosedOpen.interiorDivisorForgetEquiv
#check JainFirst.CliffordClosedOpen.isEmpty_interiorDivisorModuli
#check JainFirst.CliffordClosedOpen.interiorDivisorForgetHomeomorph
#check JainFirst.CliffordClosedOpen.interiorDivisorEvaluationHomeomorph
#check JainFirst.CliffordClosedOpen.interiorDivisorEvaluationHomeomorph_apply
#check JainFirst.CliffordClosedOpen.InteriorDivisorFibre
#check JainFirst.CliffordClosedOpen.interiorDivisorFibreEquiv
#check JainFirst.CliffordClosedOpen.card_interiorDivisorFibre
#check JainFirst.CliffordClosedOpen.card_interiorDivisorFibre_eq_intersection
#check JainFirst.CliffordClosedOpen.interiorDivisorDiscCount
#check JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_eq_universalDivisorDiscCount
#check JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_eq_weight
#check JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_class
#check JainFirst.CliffordClosedOpen.sum_interiorDivisorDiscCount
#check JainFirst.CliffordClosedOpen.divisorDiscFormula_of_interiorInsertions
#check JainFirst.CliffordClosedOpen.instFiniteInteriorDivisorFibre
#check JainFirst.CliffordClosedOpen.instTopologicalSpaceInteriorDivisorModuli

#print axioms JainFirst.CliffordClosedOpen.poleInsertion_class_eq
#print axioms JainFirst.CliffordClosedOpen.existsUnique_poleInsertion
#print axioms JainFirst.CliffordClosedOpen.poleInsertion_multiplicity
#print axioms JainFirst.CliffordClosedOpen.poleInsertion_deriv_ne_zero
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorDiscs
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorReparametrization
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorDiscs.class_eq
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorReparametrization_iff
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorSetoid
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorModuli
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorModuli.mk
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorModuli.mk_eq_mk_iff
#print axioms JainFirst.CliffordClosedOpen.forgetInteriorDivisor
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorEvaluation
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorEvaluation_mk
#print axioms JainFirst.CliffordClosedOpen.forgetInteriorDivisor_injective
#print axioms JainFirst.CliffordClosedOpen.forgetInteriorDivisor_surjective
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorForgetEquiv
#print axioms JainFirst.CliffordClosedOpen.isEmpty_interiorDivisorModuli
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorForgetHomeomorph
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorEvaluationHomeomorph
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorEvaluationHomeomorph_apply
#print axioms JainFirst.CliffordClosedOpen.InteriorDivisorFibre
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorFibreEquiv
#print axioms JainFirst.CliffordClosedOpen.card_interiorDivisorFibre
#print axioms JainFirst.CliffordClosedOpen.card_interiorDivisorFibre_eq_intersection
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorDiscCount
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_eq_universalDivisorDiscCount
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_eq_weight
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorDiscCount_class
#print axioms JainFirst.CliffordClosedOpen.sum_interiorDivisorDiscCount
#print axioms JainFirst.CliffordClosedOpen.divisorDiscFormula_of_interiorInsertions
#print axioms JainFirst.CliffordClosedOpen.instFiniteInteriorDivisorFibre
#print axioms JainFirst.CliffordClosedOpen.instTopologicalSpaceInteriorDivisorModuli

-- CliffordInteriorRegularity
#check JainFirst.CliffordClosedOpen.insertionLinearization
#check JainFirst.CliffordClosedOpen.insertionLinearization_surjective
#check JainFirst.CliffordClosedOpen.insertionSectionEvaluation
#check JainFirst.CliffordClosedOpen.hemisphere_poleInsertion_linear_regular
#check JainFirst.CliffordClosedOpen.interiorDivisorEvaluation_degree

#print axioms JainFirst.CliffordClosedOpen.insertionLinearization
#print axioms JainFirst.CliffordClosedOpen.insertionLinearization_surjective
#print axioms JainFirst.CliffordClosedOpen.insertionSectionEvaluation
#print axioms JainFirst.CliffordClosedOpen.hemisphere_poleInsertion_linear_regular
#print axioms JainFirst.CliffordClosedOpen.interiorDivisorEvaluation_degree

-- CliffordTotalCompletion
#check JainFirst.CliffordClosedOpen.PeriodicTotal
#check JainFirst.CliffordClosedOpen.periodicTotalDifferential
#check JainFirst.CliffordClosedOpen.periodicTotalDifferential_sq
#check JainFirst.CliffordClosedOpen.periodicNextZero
#check JainFirst.CliffordClosedOpen.periodicNextOne
#check JainFirst.CliffordClosedOpen.periodicTotalEvenCycle
#check JainFirst.CliffordClosedOpen.periodicTotalOddCycle
#check JainFirst.CliffordClosedOpen.periodicTotalHomologyEquiv
#check JainFirst.CliffordClosedOpen.periodicTotalHomologyEquiv_class
#check JainFirst.CliffordClosedOpen.periodicEvenToTotal
#check JainFirst.CliffordClosedOpen.periodicEvenToTotal_class
#check JainFirst.CliffordClosedOpen.completedTorusComplex
#check JainFirst.CliffordClosedOpen.completed_odd_subsingleton
#check JainFirst.CliffordClosedOpen.completedTotalIdentification
#check JainFirst.CliffordClosedOpen.completedTotalIdentification_evenToTotal
#check JainFirst.CliffordClosedOpen.completedTotalClosedOpen
#check JainFirst.CliffordClosedOpen.completedTotalClosedOpen_apply
#check JainFirst.CliffordClosedOpen.completedTotalIdentification_normalized
#check JainFirst.CliffordClosedOpen.completedTotalClosedOpen_eq_normalized
#check JainFirst.CliffordClosedOpen.transportedCompletedTarget
#check JainFirst.CliffordClosedOpen.actualCompletedTotalClosedOpen_eq_normalized

#print axioms JainFirst.CliffordClosedOpen.PeriodicTotal
#print axioms JainFirst.CliffordClosedOpen.periodicTotalDifferential
#print axioms JainFirst.CliffordClosedOpen.periodicTotalDifferential_sq
#print axioms JainFirst.CliffordClosedOpen.periodicNextZero
#print axioms JainFirst.CliffordClosedOpen.periodicNextOne
#print axioms JainFirst.CliffordClosedOpen.periodicTotalEvenCycle
#print axioms JainFirst.CliffordClosedOpen.periodicTotalOddCycle
#print axioms JainFirst.CliffordClosedOpen.periodicTotalHomologyEquiv
#print axioms JainFirst.CliffordClosedOpen.periodicTotalHomologyEquiv_class
#print axioms JainFirst.CliffordClosedOpen.periodicEvenToTotal
#print axioms JainFirst.CliffordClosedOpen.periodicEvenToTotal_class
#print axioms JainFirst.CliffordClosedOpen.completedTorusComplex
#print axioms JainFirst.CliffordClosedOpen.completed_odd_subsingleton
#print axioms JainFirst.CliffordClosedOpen.completedTotalIdentification
#print axioms JainFirst.CliffordClosedOpen.completedTotalIdentification_evenToTotal
#print axioms JainFirst.CliffordClosedOpen.completedTotalClosedOpen
#print axioms JainFirst.CliffordClosedOpen.completedTotalClosedOpen_apply
#print axioms JainFirst.CliffordClosedOpen.completedTotalIdentification_normalized
#print axioms JainFirst.CliffordClosedOpen.completedTotalClosedOpen_eq_normalized
#print axioms JainFirst.CliffordClosedOpen.transportedCompletedTarget
#print axioms JainFirst.CliffordClosedOpen.actualCompletedTotalClosedOpen_eq_normalized

-- CliffordGeometricClosedOpen
#check JainFirst.CliffordClosedOpen.geometricCompletedTotalComparison_of_interiorInsertions

#print axioms JainFirst.CliffordClosedOpen.geometricCompletedTotalComparison_of_interiorInsertions

-- CliffordAInfinityTotal
#check JainFirst.CliffordClosedOpen.parityPiecesEquiv
#check JainFirst.CliffordClosedOpen.parityPiecesEquiv_symm_apply
#check JainFirst.CliffordClosedOpen.aInfinityTotalEquiv
#check JainFirst.CliffordClosedOpen.aInfinityTotalEquiv_apply
#check JainFirst.CliffordClosedOpen.aInfinityTotalEquiv_comm
#check JainFirst.CliffordClosedOpen.aInfinityTotalHomologyEquiv

#print axioms JainFirst.CliffordClosedOpen.parityPiecesEquiv
#print axioms JainFirst.CliffordClosedOpen.parityPiecesEquiv_symm_apply
#print axioms JainFirst.CliffordClosedOpen.aInfinityTotalEquiv
#print axioms JainFirst.CliffordClosedOpen.aInfinityTotalEquiv_apply
#print axioms JainFirst.CliffordClosedOpen.aInfinityTotalEquiv_comm
#print axioms JainFirst.CliffordClosedOpen.aInfinityTotalHomologyEquiv

-- Public ground-field structures used in the exported map types
#check JainFirst.CliffordClosedOpen.instIsScalarTowerCompletionCarrier
#check JainFirst.CliffordClosedOpen.instIsScalarTowerLaurentCarrier
#check JainFirst.CliffordClosedOpen.instModuleCarrierCompletion
#check JainFirst.CliffordClosedOpen.instModuleCarrierLaurent
#check JainFirst.CliffordClosedOpen.instIsScalarTowerLaurentFinCarrier
#check JainFirst.CliffordClosedOpen.instModuleCarrierLaurentFin

#print axioms JainFirst.CliffordClosedOpen.instIsScalarTowerCompletionCarrier
#print axioms JainFirst.CliffordClosedOpen.instIsScalarTowerLaurentCarrier
#print axioms JainFirst.CliffordClosedOpen.instModuleCarrierCompletion
#print axioms JainFirst.CliffordClosedOpen.instModuleCarrierLaurent
#print axioms JainFirst.CliffordClosedOpen.instIsScalarTowerLaurentFinCarrier
#print axioms JainFirst.CliffordClosedOpen.instModuleCarrierLaurentFin

