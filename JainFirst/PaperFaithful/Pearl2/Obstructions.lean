module

public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.Floer.LocalPearlReduction

/-!
# Why the native carrier identification cannot be omitted

An empty operation presentation has every solution-level positivity and index
property vacuously. It cannot be compared to the actual J0 triangle evaluation
fibre, which has one point in each diagonal class. This includes the genuine
cobordism branch: classwise boundary parity rules out that comparison as well.

Thus the remaining native realization is mathematically necessary. The fixed-J0
geometric theorems cannot establish it for an arbitrary `OperationFamily`.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

open Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- CE01/CE04, construction-existence. An explicit presentation with no configurations.
It is an obstruction example, and is never asserted to be the native pearl family. -/
def emptyTriangleFamily : Pearl.OperationFamily (Fin 4)
    IntegralTrineRelativeSecondHomology where
  moduli _ _ _ := Empty
  relClass _ _ _ := Empty.elim

/-- CE04, construction-existence. All fibres of the obstruction example are finite. -/
theorem emptyTriangleFamily_finite : emptyTriangleFamily.FiniteFibres :=
  fun _ _ _ ↦ inferInstanceAs (Finite Empty)

/-- AD04, adaptation. Index/positivity conditions alone do not identify native counts:
the empty presentation satisfies the entire individual rigid index assertion. -/
theorem emptyTriangleFamily_rigidIndex :
    emptyTriangleFamily.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z u
  exact Empty.elim u

/-- AD04, adaptation. Positive classes alone also cannot supply the missing comparison. -/
theorem emptyTriangleFamily_positiveClasses :
    emptyTriangleFamily.PositiveClasses trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z u
  exact Empty.elim u

/-- CE01/AD03, construction-existence/adaptation. Even finite fibres, the full rigid
index assertion and positive classes do not imply the nullary comparison. Both an
exhaustive fibre equivalence and a genuine compact classwise cobordism are impossible
for this example, because the actual J0 diagonal-class count is odd. -/
theorem emptyTriangleFamily_not_nullaryComparison (p : triangle) :
    ¬ TriangleNullaryComparison emptyTriangleFamily p := by
  intro h
  have hc := triangleCurvature_of_nullaryComparison emptyTriangleFamily
    emptyTriangleFamily_finite p h
  have he := hc 0
  have hz : (emptyTriangleFamily.counts emptyTriangleFamily_finite).singleCoeff ![] 0 = 0 := by
    simp [Pearl.OperationFamily.counts, emptyTriangleFamily, modTwoClassCount]
  change (emptyTriangleFamily.counts emptyTriangleFamily_finite).singleCoeff ![] 0 =
    if (0 : Fin 4) = 0 then
      ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i)
        (triangleEvaluationCount triangleProductStructure p i) else 0 at he
  rw [hz, ite_eq_left rfl] at he
  have hcoeff := congrArg (fun a : AddMonoidAlgebra (ZMod 2)
    IntegralTrineRelativeSecondHomology ↦ a.coeff (trineDiagonalBasis 0)) he
  have hone : (0 : ZMod 2) = 1 := by
    simp [Fin.sum_univ_three, triangleEvaluationCount_eq_one,
      trineDiagonalBasis.injective.eq_iff] at hcoeff
  exact zero_ne_one hone

end JainFirst.PaperFaithful.Pearl2
