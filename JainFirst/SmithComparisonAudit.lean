module

public import JainFirst.SmithAdicCompletion
public import JainFirst.SmithCompletedClosedOpen
public import JainFirst.SmithComparisonObstructions
public import JainFirst.SmithUnitEvaluation
public import JainFirst.SmithCompletionSupport

/-!
# SMC declaration and dependency audit

The commands below print every public declaration's exact Lean type and dependencies.
The accompanying `SmithComparisonAudit.txt` is the checked output.

The proved comparison is the E1 case of Smith Theorem 4.5, exactly the case used by
Proposition 4.6. It applies to total differential modules, including parity complexes,
with F0 = G0 = top, decreasing complete separated filtrations, filtered differentials
and map, and a quasi-isomorphism on EVERY graded piece. No theorem for arbitrary later
pages is claimed. No Noetherian, flatness, characteristic, or reducedness assumption
is hidden in this comparison. Noetherianity is used for finite-module completeness
and finite generation of ideal powers on infinite products; flatness for cohomology
base change is reused from `periodicCohomologyBaseChangeIso`.

## Every remaining input of the conditional applications

* `closedOpen_injective_of_filtered_comparison`: the actual modules, differentials,
  chain map Theta and filtrations; square-zero and chain-map equations; completeness,
  exhaustiveness and filtration preservation; every actual graded homology map bijective;
  a K-linear completedCOZero injective; actual CO and Phi maps; and the square equation.
  The adic variant replaces the filtration inputs by the ideal I and Mathlib's
  IsAdicComplete instances. It retains the actual graded bijectivity, square and
  completedCOZero injectivity inputs. Its scalar towers are explicit typeclass parameters.
* `homologyMap_bijective_of_unit_evaluation`: actual theta and Pi chain maps; square-zero
  and chain-map equations; H(Pi) injective; and Pi(theta x) - x in range d for EVERY
  cycle x. This proves theta quasi-isomorphic; it does not construct the mixed
  Hochschild complex or prove Appendix B's assertion about Pi.
* `completedLengthZero_injective` and `completedLengthZeroKoszul_injective`: a ground
  field of characteristic 2, finitely many variables, unit roots with roots^2 = q,
  and an injective actual uncompleted K-linear COZero into LaurentJacobian q.
  The Koszul variant explicitly also takes q_i != 0 (implied by the unit-root condition).
* `completedClosedOpen_koszul_bijective`: the same coefficient conditions and a bijective
  uncompleted COZero into the EXISTING Koszul complex's even cohomology. Its completed
  map is the EXISTING Floer.completedClosedOpen, not an arbitrary chosen equivalence.
  Identifying the geometric torus complex with this model is still required.
* `completionUnit_bijective_of_nilpotent_support` and
  `completedPeriodicCohomology_bijective_of_nilpotent_support`: Noetherian coefficient
  ring, finite module (respectively finite cohomology in the stated parity), and the
  explicit equation I^n times that module = 0. Their canonical maps are proved bijective.
  The actual generator cohomology's coefficient action/support is still to be identified.

All remaining algebraic hypotheses of the infrastructure lemmas are the explicit
module/ring, completeness, finite-generation, filteredness, and chain-map assumptions
visible in their printed types. They are proved tools, not geometric instances.

## Remaining work and size estimates

Estimates count new Lean lines and assume the project's weighted Floer foundations.
They are planning estimates, not verified bounds.

* Mixed-Hochschild/unit evaluation: identify the mixed bar model and prove the parity,
  cohomologically unital Appendix B evaluation theorem, then identify gr Theta with
  id tensor theta on all pieces: 1,200-2,500 lines. Reuse lead: pinned Tau Ceti
  Algebra/Homology/AInfinity/Module/Right/Yoneda.lean, quasiIso_yonedaEval, is strictly
  unital and integer-graded; it does not directly discharge this parity premise.
* Weighted Theta and the completed square: construct the actual maps and prove the
  gluing/homotopy identities with multiplicative weights: 1,200-3,000 lines beyond
  the analytic count identities. Twisting is not merely a boundary local system.
* Geometric torus Koszul and COZero identification (Proposition C.7): 600-1,500 lines
  after the weighted basic-disc counts. Completion and non-reduced support are done.
* Proposition 7.1(ii) and Corollary 7.2: identify the geometric generator map with the
  Koszul endomorphism comparison, identify its coefficient action/nilpotent support, and
  reconcile the special pearl data with the global functor: 800-2,000 lines on top
  of the existing Koszul endomorphism work. Flatness alone is not completion invariance.
* Generation and full-faithfulness: the existing ClosedOpenGeneration and
  MirrorSplitGeneration still require the actual pairing/adjointness, annulus and bar
  realization, exact extension, shifted comparison, and generator comparison inputs.
  They are not proved by the algebraic square in this card; 2,000-5,000 lines, overlapping
  other generation/mirror cards and excluding analytic foundations.

No failed characteristic-two or reducedness hypothesis was found in the correct
comparison. Eliminating higher operations by a 1-equivalence fails for the one-equator
case in characteristic two (Smith arXiv:1910.01096v3, Example 6.17). The weighted
versions of the remaining geometric comparison and generation statements still need
actual proofs, as anticipated by Smith Remark 1.16(iii).

Two literal stronger claims in the task are false, as the counterexample declarations
show: graded injectivity alone, and an S-linear injection of S tensor[K] QH into a
nonzero-variable finite-length Jacobian. The correct source of the square is QH over K.
Tensoring over the Laurent coefficient ring with the Jacobian module action is a
different operation and is handled by the existing completion equivalences.
-/

#check JainFirst.SmithComparison.completionUnit_bijective_of_nilpotent_support
#check JainFirst.SmithComparison.completedPeriodicCohomology_bijective_of_nilpotent_support

#print axioms JainFirst.SmithComparison.completionUnit_bijective_of_nilpotent_support
#print axioms JainFirst.SmithComparison.completedPeriodicCohomology_bijective_of_nilpotent_support

#check JainFirst.SmithComparison.GradedPiece
#check JainFirst.SmithComparison.gradedMap
#check JainFirst.SmithComparison.gradedMap_mk
#check JainFirst.SmithComparison.gradedMap_square
#check JainFirst.SmithComparison.gradedMap_comm
#check JainFirst.SmithComparison.completeFiltration_prod
#check JainFirst.SmithComparison.homologyMap_bijective_of_complete
#check JainFirst.SmithComparison.adicFiltration
#check JainFirst.SmithComparison.completeFiltration_adic
#check JainFirst.SmithComparison.adicComplete_of_completeFiltration
#check JainFirst.SmithComparison.preserves_adicFiltration
#check JainFirst.SmithComparison.homologyMap_bijective_of_adic
#check JainFirst.SmithComparison.piFiltration
#check JainFirst.SmithComparison.mem_piFiltration
#check JainFirst.SmithComparison.completeFiltration_pi
#check JainFirst.SmithComparison.ideal_smul_top_pi
#check JainFirst.SmithComparison.completeFiltration_adic_pi
#check JainFirst.SmithComparison.adicComplete_pi
#check JainFirst.SmithComparison.completeFiltration_adic_finite
#check JainFirst.SmithComparison.lengthFiltration
#check JainFirst.SmithComparison.lengthFiltration_zero
#check JainFirst.SmithComparison.completeFiltration_length
#check JainFirst.SmithComparison.completeFiltration_powerSeries
#check JainFirst.SmithComparison.homologyMap_bijective_of_unit_evaluation
#check JainFirst.SmithComparison.closedOpen_injective_of_filtered_comparison
#check JainFirst.SmithComparison.closedOpen_injective_of_adic_comparison
#check JainFirst.SmithComparison.completedJacobianLinearEquiv
#check JainFirst.SmithComparison.completedLengthZero_injective
#check JainFirst.SmithComparison.completedKoszulEvenEquiv
#check JainFirst.SmithComparison.completedLengthZeroKoszul_injective
#check JainFirst.SmithComparison.completedClosedOpen_koszul_bijective
#check JainFirst.SmithComparison.torsionDifferential
#check JainFirst.SmithComparison.torsionDifferential_apply
#check JainFirst.SmithComparison.torsionDifferential_square
#check JainFirst.SmithComparison.torsionInclusion_comm
#check JainFirst.SmithComparison.torsionFiltration
#check JainFirst.SmithComparison.torsionInclusion_filtered
#check JainFirst.SmithComparison.torsionDifferential_filtered
#check JainFirst.SmithComparison.torsionGradedCohomologyMap
#check JainFirst.SmithComparison.torsionInclusion_graded_injective
#check JainFirst.SmithComparison.torsionInclusion_homology_not_injective
#check JainFirst.SmithComparison.powerSeries_graded_injective_counterexample
#check JainFirst.SmithComparison.tensor_to_annihilated_not_injective
#check JainFirst.SmithComparison.powerSeriesTensor_to_squareZero_not_injective

#print axioms JainFirst.SmithComparison.GradedPiece
#print axioms JainFirst.SmithComparison.gradedMap
#print axioms JainFirst.SmithComparison.gradedMap_mk
#print axioms JainFirst.SmithComparison.gradedMap_square
#print axioms JainFirst.SmithComparison.gradedMap_comm
#print axioms JainFirst.SmithComparison.completeFiltration_prod
#print axioms JainFirst.SmithComparison.homologyMap_bijective_of_complete
#print axioms JainFirst.SmithComparison.adicFiltration
#print axioms JainFirst.SmithComparison.completeFiltration_adic
#print axioms JainFirst.SmithComparison.adicComplete_of_completeFiltration
#print axioms JainFirst.SmithComparison.preserves_adicFiltration
#print axioms JainFirst.SmithComparison.homologyMap_bijective_of_adic
#print axioms JainFirst.SmithComparison.piFiltration
#print axioms JainFirst.SmithComparison.mem_piFiltration
#print axioms JainFirst.SmithComparison.completeFiltration_pi
#print axioms JainFirst.SmithComparison.ideal_smul_top_pi
#print axioms JainFirst.SmithComparison.completeFiltration_adic_pi
#print axioms JainFirst.SmithComparison.adicComplete_pi
#print axioms JainFirst.SmithComparison.completeFiltration_adic_finite
#print axioms JainFirst.SmithComparison.lengthFiltration
#print axioms JainFirst.SmithComparison.lengthFiltration_zero
#print axioms JainFirst.SmithComparison.completeFiltration_length
#print axioms JainFirst.SmithComparison.completeFiltration_powerSeries
#print axioms JainFirst.SmithComparison.homologyMap_bijective_of_unit_evaluation
#print axioms JainFirst.SmithComparison.closedOpen_injective_of_filtered_comparison
#print axioms JainFirst.SmithComparison.closedOpen_injective_of_adic_comparison
#print axioms JainFirst.SmithComparison.completedJacobianLinearEquiv
#print axioms JainFirst.SmithComparison.completedLengthZero_injective
#print axioms JainFirst.SmithComparison.completedKoszulEvenEquiv
#print axioms JainFirst.SmithComparison.completedLengthZeroKoszul_injective
#print axioms JainFirst.SmithComparison.completedClosedOpen_koszul_bijective
#print axioms JainFirst.SmithComparison.torsionDifferential
#print axioms JainFirst.SmithComparison.torsionDifferential_apply
#print axioms JainFirst.SmithComparison.torsionDifferential_square
#print axioms JainFirst.SmithComparison.torsionInclusion_comm
#print axioms JainFirst.SmithComparison.torsionFiltration
#print axioms JainFirst.SmithComparison.torsionInclusion_filtered
#print axioms JainFirst.SmithComparison.torsionDifferential_filtered
#print axioms JainFirst.SmithComparison.torsionGradedCohomologyMap
#print axioms JainFirst.SmithComparison.torsionInclusion_graded_injective
#print axioms JainFirst.SmithComparison.torsionInclusion_homology_not_injective
#print axioms JainFirst.SmithComparison.powerSeries_graded_injective_counterexample
#print axioms JainFirst.SmithComparison.tensor_to_annihilated_not_injective
#print axioms JainFirst.SmithComparison.powerSeriesTensor_to_squareZero_not_injective
