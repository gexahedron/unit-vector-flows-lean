module

public import JainFirst.PaperFaithful.Pearl.LocalConstruction
public import JainFirst.Native.SliceTriangleCounts
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.Floer.LocalPearlReduction
import all JainFirst.Native.SliceTriangleCounts

/-!
# Accepted local trine families cannot have empty configuration domains

The actual J0 evaluation count in each of the three positive diagonal classes is
one. Both the nullary comparison and the unary marked-incidence comparison preserve
that coefficient before weighting. Consequently an accepted local trine family has
an actual configuration in every one of those classes, in both arities.

This proves nonemptiness of the presented configuration domains. It does not assert
that a presentation already has a native geometric pearl realization; that remains
CE04. No literature theorem or ordinary construction is used in the J0 coefficient.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- DS08/DS09/AD03: every actual positive diagonal class has coefficient one in the
full class-refined J0 evaluation cycle. Distinct basis classes cannot cancel. -/
theorem triangleEvaluationCycle_diagonalCoefficient (p : triangle) (i : Fin 3) :
    (Pearl.triangleEvaluationCycle p).coeff (trineDiagonalBasis i) = 1 := by
  classical
  simp [Pearl.triangleEvaluationCycle_eq, triangleEvaluationCount,
    Native.Slice.Block.triangleClass_count, Finsupp.single_apply,
    trineDiagonalBasis.injective.eq_iff]

variable (T : Pearl.TriangleData) (hf : T.family.FiniteFibres) (p : triangle)
  (h : Pearl.TriangleAccepted T hf p)

include h

/-- AD03/AD04/CE04: an accepted trine family has nullary coefficient one in each
positive diagonal class, even when J0 comparison is a cobordism rather than a bijection. -/
theorem triangleAccepted_nullary_diagonalCoefficient (i : Fin 3) :
    ((T.family.counts hf).singleCoeff ![] 0).coeff (trineDiagonalBasis i) = 1 := by
  have hc := T.curvature hf p h 0
  change (T.family.counts hf).singleCoeff ![] 0 = _ at hc
  rw [ite_eq_left rfl, ← Pearl.triangleEvaluationCycle_eq] at hc
  rw [hc, triangleEvaluationCycle_diagonalCoefficient]

/-- AD03/AD04/CE04: the accepted native-incidence clause also forces coefficient
one in every positive class of the degree-one-to-unit unary entry, before weighting. -/
theorem triangleAccepted_unary_diagonalCoefficient (i : Fin 3) :
    ((T.family.counts hf).singleCoeff ![1] 0).coeff (trineDiagonalBasis i) = 1 := by
  rw [Pearl.triangle_firstEntry_eq_evaluationCycle (T.family.counts hf) p
    Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero (T.firstDifferential hf p h),
    triangleEvaluationCycle_diagonalCoefficient]

/-- CE04/AD03/AD04: an empty nullary or unary count family cannot satisfy the local
trine acceptance. In each of the three actual positive classes both configuration
domains have contributing elements. No weighted cancellation or nonzero count axiom
is assumed; the witnesses follow from the geometric J0 count and the comparisons. -/
theorem triangleAccepted_exists_nullary_and_unary (i : Fin 3) :
    (∃ u : T.family.moduli 0 ![] 0, T.family.relClass 0 ![] 0 u = trineDiagonalBasis i) ∧
      ∃ u : T.family.moduli 1 ![1] 0,
        T.family.relClass 1 ![1] 0 u = trineDiagonalBasis i := by
  constructor
  · apply T.family.exists_configuration_of_coefficient_ne_zero hf
    rw [triangleAccepted_nullary_diagonalCoefficient T hf p h i]
    exact one_ne_zero
  · apply T.family.exists_configuration_of_coefficient_ne_zero hf
    rw [triangleAccepted_unary_diagonalCoefficient T hf p h i]
    exact one_ne_zero

end JainFirst.PaperFaithful
