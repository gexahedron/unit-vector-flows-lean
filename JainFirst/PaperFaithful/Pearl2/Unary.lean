module

public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-!
# First-entry incidence from an exhaustive actual evaluation-fibre comparison

The geometric disc/Morse incidence must still identify every native first-entry
configuration with its actual one-marked J0 disc through the fixed output point.
Once that full class-preserving equivalence is supplied, the proved J0 fibre and
circle computations give `TriangleFirstIncidence`. A coefficient identity or
weighted vanishing statement is never an input.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- CE04/AD03/AD04, adaptation. An exhaustive, full-class-preserving actual
native-unary-to-evaluation-fibre comparison discharges the first-entry incidence
assertion. The geometric uniqueness of the second marked Morse incidence is the
native construction needed for this comparison; no count formula is assumed. -/
theorem triangleFirstIncidence_of_evaluationEquivalence
    (D : Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (p : triangle)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0)
    (cycle : IntegralTrineRelativeSecondHomology → TrineModTwoH₁)
    (hcycle : ∀ B, cycle B = triangleClasswiseSecondEvaluationCycle p B)
    (e : D.moduli 1 ![1] 0 ≃ Pearl.TriangleEvaluationFibre p)
    (he : ∀ u, D.relClass 1 ![1] 0 u = Pearl.triangleEvaluationClass p (e u)) :
    Pearl.TriangleFirstIncidence D a cycle := by
  classical
  let : Finite (D.moduli 1 ![1] 0) := Finite.of_equiv (Pearl.TriangleEvaluationFibre p) e.symm
  have hcount : modTwoClassCount (D.relClass 1 ![1] 0) = Pearl.triangleEvaluationCycle p := by
    exact PSS.classCount_equiv e _ (Pearl.triangleEvaluationClass p) he
  intro B
  rw [← modTwoClassCount_apply (D.relClass 1 ![1] 0) B, hcount,
    triangleEvaluationCycle_eq_sum, hcycle B]
  simp only [triangleClasswiseSecondEvaluationCycle, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', AddMonoidAlgebra.coeff_single, Finsupp.single_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hB : B = trineDiagonalBasis i
  · simp [hB, triangleSecondEvaluationCycle_eq_boundary,
      trine_kronecker_discBoundaryModTwo i a ha]
  · simp [hB, Ne.symm hB]

end JainFirst.PaperFaithful.Pearl2
