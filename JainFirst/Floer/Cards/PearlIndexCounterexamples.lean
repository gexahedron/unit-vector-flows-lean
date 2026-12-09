module

public import JainFirst.Floer.LocalPearlReduction

/-!
# Pearl index counterexamples for arbitrary counts

The count types allow a nonzero nullary coefficient in the zero class. At the
degree-two output this coefficient satisfies the dimension equation, but its
Maslov index is zero.
-/

public noncomputable section

namespace JainFirst.Floer

open FloerCountData

private theorem classIndex_counterexample {I Λ : Type*} [DecidableEq I] [AddCommMonoid Λ]
    (degree : I → ℤ) (maslov : Λ →+ ℤ) (z : I) :
    ∃ counts : SingleObject (AddMonoidAlgebra (ZMod 2) Λ) I,
      (counts.singleCoeff ![] z).coeff 0 = 1 ∧ ¬ counts.ClassIndex degree maslov := by
  let counts : SingleObject (AddMonoidAlgebra (ZMod 2) Λ) I :=
    ⟨fun n _ _ y ↦ if n = 0 ∧ y = z then AddMonoidAlgebra.single 0 1 else 0⟩
  have hcoeff : (counts.singleCoeff ![] z).coeff 0 = 1 := by
    simp [singleCoeff, counts, AddMonoidAlgebra.coeff_single]
  refine ⟨counts, hcoeff, fun hindex ↦ ?_⟩
  have hpos := (hindex 0 ![] z 0 (hcoeff.trans_ne one_ne_zero)).2.2 rfl
  rw [map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- A trine coefficient table with a nullary count in class zero violates the pearl index rule. -/
theorem trianglePearlIndex_counterexample :
    ∃ counts : TrinePearlCounts,
      (counts.singleCoeff ![] 2).coeff 0 = 1 ∧ ¬ TrianglePearlIndex counts :=
  classIndex_counterexample trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom 2

/-- An antidiagonal coefficient table with a nullary count in class zero violates the pearl
index rule. -/
theorem antidiagonalPearlIndex_counterexample :
    ∃ counts : AntidiagonalPearlCounts,
      (counts.singleCoeff ![] 1).coeff 0 = 1 ∧ ¬ AntidiagonalPearlIndex counts :=
  classIndex_counterexample antidiagonalPearlDegree antidiagonalRelativeMaslov.hom.toAddMonoidHom 1

end JainFirst.Floer
