module

public import JainFirst.CliffordSmithBridge

/-!
# SMC2: statement, dependency, and remaining-input audit

The commands print the exact types and dependency sets of every public declaration added
by SMC2. Output is recorded in `.lake/scratch_SMC2/CliffordClosedOpenAudit.txt`.

## What is unconditional

The stipulated quantum presentation `K[x]/(x_i^2 - q_i)` maps canonically to the existing
Laurent Jacobian by `x_i -> z_i`. For every field and nonzero weights this is an isomorphism
of K-algebras. The other pole gives `q_i/z_i`, equal to `z_i` in the quotient. The logarithmic
derivative is their difference, hence ZERO in the Jacobian; it is not the image of `x_i`.
The theorem `coordinate_ne_logarithmicDerivative` makes the distinction explicit at the
characteristic-two critical point.

The counted equator torus is proved to coincide with the existing round Clifford torus
under `equatorRoundProduct`. The divisor-weighted sums of the existing hemisphere
boundary-evaluation fibre counts and relative intersection numbers are fully computed.
Their sum is the integrated disc potential, and their difference is the actual logarithmic
derivative.

In characteristic two, unit roots identify the whole Jacobian with the truncated polynomial
algebra, its localization at the critical point, and its completed quotient, all as
K-algebras. This reuses the existing nilpotent-support completion theorem. The existing
regular-local power-series and flatness theorems apply without any new premise.
The uncompleted map to the existing Koszul model and its ACTUAL scalar extension
`Floer.completedClosedOpen` are both proved bijective. Algebraic closedness supplies the
roots for every family of unit weights.

## Every remaining geometric hypothesis

* `DivisorDiscFormula q p CO` means, for EVERY pole divisor d=(i,b),
  `CO (pointClass q i) = mk (sum_v card(ev_v^-1(p)) * (beta_v.D_d) * weight_v)`.
  Here `ev_v` is the EXISTING `hemisphereEvaluationEquiv`, `beta_v` is the EXISTING
  `hemisphereClass v`, `beta_v.D_d` is `torusHemisphereDegree d`, and `weight_v` is
  `equatorUniversalHemisphereWeight q v`. This asserts that the ACTUAL closed-open
  interior divisor insertion computes this sum. The interior constraint is a factor
  pole divisor, not an ambient point when N>1. It is an OPEN premise, not derived merely
  from the one-boundary-marked moduli quotient.
* A geometric torus complex C and its actual map co must be supplied. `identify` is an
  S-LINEAR equivalence `H^0(C) ~= LaurentJacobian q`. `hOdd` asserts vanishing of H^1(C).
  These are precisely the remaining geometric torus/Jacobian identification; they hold
  unconditionally for the existing Koszul complex. Alternatively an explicitly supplied
  S-linear complex isomorphism with that model discharges `HasLaurentJacobian` via
  `hasLaurentJacobian_of_koszulIso`; that isomorphism is also an OPEN geometric input.
* `COJac` has type `SphereQuantumPresentation q ->_Alg[K] LaurentJacobian q`, and
  `hAlg : forall a, identify (co a) = COJac a`. This is the actual multiplicativity,
  unitality and scalar compatibility of co under the identification. Generator values
  of a merely linear map do not suffice for N>1. No algebra law is inferred from the
  integrated boundary disc counts.
* The normalization-based versions replace `DivisorDiscFormula` by the EXISTING
  `CliffordLengthZeroNormalization` premise, which is explicitly the x_i -> z_i formula.
* `closedOpen_bijective_of_presentation` takes an actual quantum algebra Q and a
  K-algebra presentation `present : Q ~= SphereQuantumPresentation q`; its map CO must
  be a K-algebra map with the specified generator values. There is no separate geometric
  quantum product defined by sphere counts in the current project. The quotient specified
  in the task is fully handled; constructing such a quantum product and proving its
  presentation would be an additional geometric task, not a proved conclusion here.

## Every remaining Smith-square input

`closedOpen_injective_of_normalized_adic_square` retains the actual coefficient algebra A,
modules M,N, ideal I, their IsAdicComplete instances, differentials d,e, chain map Theta,
the two square-zero equations and chain-map equation, bijectivity of the ACTUAL induced
homology map on EVERY associated graded piece, actual completedCOZero, CO and Phi maps,
and the exact completed square equation. Its additional `target` is the K-linear
identification of the completed Jacobian with homology of d. `hModel` identifies the
ACTUAL completedCOZero with `target` composed with `completedQuantumJacobianEquiv`.
The periodic version of `hModel` is proved by `completedEvenIdentification_normalized`,
using the actual `completedClosedOpen` and the induced scalar-extension identification.
The earlier `hCompleted` injectivity premise is DISCHARGED, not assumed. The actual square,
Theta, graded comparison and target/model identification are all OPEN for geometry.
There is no S tensor[K] QH source, reducedness assumption or Hessian hypothesis.

## Remaining size estimates

Assuming the project's weighted pearl/cochain and gluing foundations:
* Geometric torus Koszul/Jacobian identification, odd vanishing, and product compatibility:
  400-900 new Lean lines.
* Actual interior-divisor insertion count formula and its relation to co: 200-500 lines.
  Matching the standard spin orientation outside characteristic two is an additional
  input; the algebraic statements themselves work in every characteristic.
* If a quantum product from actual sphere counts is required, its construction and sphere
  product presentation are outside the stipulated polynomial-algebra calculation:
  approximately 500-1,200 lines after the sphere-count foundations.
* Identifying the actual completed total differential module and transporting the proved
  periodic normalized-map formula to `target`/`hModel`: 40-120 lines once C and co are fixed.
* Actual weighted Theta/square and EVERY graded comparison remain the previous SMC inputs:
  approximately 1,200-3,000 and 1,200-2,500 lines respectively, overlapping other cards.
These are estimates, not verified bounds. SMC2 does not close the geometric C.7 card.

## Source correction

Smith arXiv:2308.03438v4 Appendix C.3 states Proposition C.7 in the twisted form; C.8
incorporates all weights at once and is unnecessary here. [57]'s integral-domain twisted
statement is Proposition 4.13 in arXiv:1802.00424v5, NOT v1: the fetched v1 is the earlier
15-page version and has no such proposition. Smith's journal-reference numbering is 4.14.
Sources: https://arxiv.org/html/2308.03438v4#A3.SS3 and
https://arxiv.org/html/1802.00424v5#S4.SS5 .
-/

#check JainFirst.CliffordClosedOpen.pointClass
#check JainFirst.CliffordClosedOpen.jacobianCoordinate
#check JainFirst.CliffordClosedOpen.pointClass_sq
#check JainFirst.CliffordClosedOpen.quantumToJacobian
#check JainFirst.CliffordClosedOpen.quantumToJacobian_mk
#check JainFirst.CliffordClosedOpen.quantumToJacobian_pointClass
#check JainFirst.CliffordClosedOpen.quantumToJacobian_bijective
#check JainFirst.CliffordClosedOpen.quantumJacobianEquiv
#check JainFirst.CliffordClosedOpen.quantumJacobianEquiv_pointClass
#check JainFirst.CliffordClosedOpen.quantumJacobianEquiv_symm_coordinate
#check JainFirst.CliffordClosedOpen.jacobianCoordinate_eq_inverseWeight
#check JainFirst.CliffordClosedOpen.logarithmicDerivative_eq_zero
#check JainFirst.CliffordClosedOpen.jacobianCoordinate_isUnit
#check JainFirst.CliffordClosedOpen.quantumPresentation_algHom_ext
#check JainFirst.CliffordClosedOpen.closedOpen_eq_quantumToJacobian
#check JainFirst.CliffordClosedOpen.closedOpen_bijective_of_normalization
#check JainFirst.CliffordClosedOpen.closedOpen_bijective_of_presentation
#check JainFirst.CliffordClosedOpen.hemisphereFibreCard
#check JainFirst.CliffordClosedOpen.hemisphereFibreCard_eq_one
#check JainFirst.CliffordClosedOpen.universalDivisorDiscCount
#check JainFirst.CliffordClosedOpen.universalDivisorDiscCount_eq_weight
#check JainFirst.CliffordClosedOpen.universalDivisorDiscCount_inner
#check JainFirst.CliffordClosedOpen.universalDivisorDiscCount_outer
#check JainFirst.CliffordClosedOpen.universalDivisorDiscCount_class
#check JainFirst.CliffordClosedOpen.divisorCount_difference_eq_logarithmicDerivative
#check JainFirst.CliffordClosedOpen.sum_universalDivisorDiscCount
#check JainFirst.CliffordClosedOpen.weightedDiscCount_eq_evaluation_divisorCounts
#check JainFirst.CliffordClosedOpen.DivisorDiscFormula
#check JainFirst.CliffordClosedOpen.divisorDiscFormula_iff_normalization
#check JainFirst.CliffordClosedOpen.cliffordLengthZeroNormalization_of_divisorDiscFormula
#check JainFirst.CliffordClosedOpen.closedOpen_bijective_of_divisorDiscFormula
#check JainFirst.CliffordClosedOpen.nonzeroWeights_of_roots
#check JainFirst.CliffordClosedOpen.LocalizedJacobian
#check JainFirst.CliffordClosedOpen.jacobianLocalizationEquiv
#check JainFirst.CliffordClosedOpen.jacobianLocalizationEquiv_mk
#check JainFirst.CliffordClosedOpen.localizedQuantumJacobianEquiv
#check JainFirst.CliffordClosedOpen.jacobianSquareZeroEquiv
#check JainFirst.CliffordClosedOpen.jacobianSquareZeroEquiv_coordinate
#check JainFirst.CliffordClosedOpen.coordinate_ne_logarithmicDerivative
#check JainFirst.CliffordClosedOpen.completedQuantumJacobianEquiv
#check JainFirst.CliffordClosedOpen.completedQuantumJacobianEquiv_pointClass
#check JainFirst.CliffordClosedOpen.koszulLengthZero
#check JainFirst.CliffordClosedOpen.identify_koszulLengthZero
#check JainFirst.CliffordClosedOpen.koszulLengthZero_bijective
#check JainFirst.CliffordClosedOpen.cliffordLengthZeroNormalization_koszulLengthZero
#check JainFirst.CliffordClosedOpen.completed_koszulLengthZero_bijective
#check JainFirst.CliffordClosedOpen.exists_completed_koszulLengthZero_bijective
#check JainFirst.CliffordClosedOpen.hasLaurentJacobian_of_koszulIso
#check JainFirst.CliffordClosedOpen.lengthZero_bijective_of_normalization
#check JainFirst.CliffordClosedOpen.completed_lengthZero_bijective_of_normalization
#check JainFirst.CliffordClosedOpen.equatorRoundProduct_mem_cliffordTorus_iff
#check JainFirst.CliffordClosedOpen.geometricLengthZero_bijective_of_divisorCounts
#check JainFirst.CliffordClosedOpen.geometricCompletedLengthZero_bijective_of_divisorCounts
#check JainFirst.CliffordClosedOpen.completedEvenIdentification
#check JainFirst.CliffordClosedOpen.completedEvenIdentification_completedClosedOpen
#check JainFirst.CliffordClosedOpen.completedEvenIdentification_normalized
#check JainFirst.CliffordClosedOpen.closedOpen_injective_of_normalized_adic_square

#print axioms JainFirst.CliffordClosedOpen.pointClass
#print axioms JainFirst.CliffordClosedOpen.jacobianCoordinate
#print axioms JainFirst.CliffordClosedOpen.pointClass_sq
#print axioms JainFirst.CliffordClosedOpen.quantumToJacobian
#print axioms JainFirst.CliffordClosedOpen.quantumToJacobian_mk
#print axioms JainFirst.CliffordClosedOpen.quantumToJacobian_pointClass
#print axioms JainFirst.CliffordClosedOpen.quantumToJacobian_bijective
#print axioms JainFirst.CliffordClosedOpen.quantumJacobianEquiv
#print axioms JainFirst.CliffordClosedOpen.quantumJacobianEquiv_pointClass
#print axioms JainFirst.CliffordClosedOpen.quantumJacobianEquiv_symm_coordinate
#print axioms JainFirst.CliffordClosedOpen.jacobianCoordinate_eq_inverseWeight
#print axioms JainFirst.CliffordClosedOpen.logarithmicDerivative_eq_zero
#print axioms JainFirst.CliffordClosedOpen.jacobianCoordinate_isUnit
#print axioms JainFirst.CliffordClosedOpen.quantumPresentation_algHom_ext
#print axioms JainFirst.CliffordClosedOpen.closedOpen_eq_quantumToJacobian
#print axioms JainFirst.CliffordClosedOpen.closedOpen_bijective_of_normalization
#print axioms JainFirst.CliffordClosedOpen.closedOpen_bijective_of_presentation
#print axioms JainFirst.CliffordClosedOpen.hemisphereFibreCard
#print axioms JainFirst.CliffordClosedOpen.hemisphereFibreCard_eq_one
#print axioms JainFirst.CliffordClosedOpen.universalDivisorDiscCount
#print axioms JainFirst.CliffordClosedOpen.universalDivisorDiscCount_eq_weight
#print axioms JainFirst.CliffordClosedOpen.universalDivisorDiscCount_inner
#print axioms JainFirst.CliffordClosedOpen.universalDivisorDiscCount_outer
#print axioms JainFirst.CliffordClosedOpen.universalDivisorDiscCount_class
#print axioms JainFirst.CliffordClosedOpen.divisorCount_difference_eq_logarithmicDerivative
#print axioms JainFirst.CliffordClosedOpen.sum_universalDivisorDiscCount
#print axioms JainFirst.CliffordClosedOpen.weightedDiscCount_eq_evaluation_divisorCounts
#print axioms JainFirst.CliffordClosedOpen.DivisorDiscFormula
#print axioms JainFirst.CliffordClosedOpen.divisorDiscFormula_iff_normalization
#print axioms JainFirst.CliffordClosedOpen.cliffordLengthZeroNormalization_of_divisorDiscFormula
#print axioms JainFirst.CliffordClosedOpen.closedOpen_bijective_of_divisorDiscFormula
#print axioms JainFirst.CliffordClosedOpen.nonzeroWeights_of_roots
#print axioms JainFirst.CliffordClosedOpen.LocalizedJacobian
#print axioms JainFirst.CliffordClosedOpen.jacobianLocalizationEquiv
#print axioms JainFirst.CliffordClosedOpen.jacobianLocalizationEquiv_mk
#print axioms JainFirst.CliffordClosedOpen.localizedQuantumJacobianEquiv
#print axioms JainFirst.CliffordClosedOpen.jacobianSquareZeroEquiv
#print axioms JainFirst.CliffordClosedOpen.jacobianSquareZeroEquiv_coordinate
#print axioms JainFirst.CliffordClosedOpen.coordinate_ne_logarithmicDerivative
#print axioms JainFirst.CliffordClosedOpen.completedQuantumJacobianEquiv
#print axioms JainFirst.CliffordClosedOpen.completedQuantumJacobianEquiv_pointClass
#print axioms JainFirst.CliffordClosedOpen.koszulLengthZero
#print axioms JainFirst.CliffordClosedOpen.identify_koszulLengthZero
#print axioms JainFirst.CliffordClosedOpen.koszulLengthZero_bijective
#print axioms JainFirst.CliffordClosedOpen.cliffordLengthZeroNormalization_koszulLengthZero
#print axioms JainFirst.CliffordClosedOpen.completed_koszulLengthZero_bijective
#print axioms JainFirst.CliffordClosedOpen.exists_completed_koszulLengthZero_bijective
#print axioms JainFirst.CliffordClosedOpen.hasLaurentJacobian_of_koszulIso
#print axioms JainFirst.CliffordClosedOpen.lengthZero_bijective_of_normalization
#print axioms JainFirst.CliffordClosedOpen.completed_lengthZero_bijective_of_normalization
#print axioms JainFirst.CliffordClosedOpen.equatorRoundProduct_mem_cliffordTorus_iff
#print axioms JainFirst.CliffordClosedOpen.geometricLengthZero_bijective_of_divisorCounts
#print axioms JainFirst.CliffordClosedOpen.geometricCompletedLengthZero_bijective_of_divisorCounts
#print axioms JainFirst.CliffordClosedOpen.completedEvenIdentification
#print axioms JainFirst.CliffordClosedOpen.completedEvenIdentification_completedClosedOpen
#print axioms JainFirst.CliffordClosedOpen.completedEvenIdentification_normalized
#print axioms JainFirst.CliffordClosedOpen.closedOpen_injective_of_normalized_adic_square
