module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumPaperNullary
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryWeights
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumPaperNullary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryWeights
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
import all JainFirst.Floer.ModuliCount
import JainFirst.PSSClassCounts

/-! Exact class counts in all four actual nullary slots, using their local finiteness. -/

public noncomputable section

open CategoryTheory Function TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false

private def nullaryIndex (D : Family) : (withMinimumCollisions D).moduli 0 ![] 0 ≃ Fin 3 :=
  (selectedMinimumNullaryEquiv D).trans TriangleNullaryCarrier.fibreEquivIndex

private theorem nullaryIndex_class (D : Family) (a : (withMinimumCollisions D).moduli 0 ![] 0) :
    (withMinimumCollisions D).relClass 0 ![] 0 a = trineDiagonalBasis (nullaryIndex D a) := by
  rw [selectedMinimumNullaryEquiv_class]
  unfold nullaryIndex TriangleNullaryCarrier.fibreEquivIndex
  rfl

/-- Every actual nullary solution has the exact output degree and Maslov index. -/
theorem selectedNullaryRigidIndex (D : Family) (z : Fin 4)
    (a : (withMinimumCollisions D).moduli 0 ![] z) :
    z = 0 ∧ trineRelativeMaslov ((withMinimumCollisions D).relClass 0 ![] z a) = 2 := by
  by_cases hz : z = 0
  · subst z
    exact ⟨rfl, (congrArg trineRelativeMaslov (nullaryIndex_class D a)).trans
      (trineRelativeMaslov_diagonalBasis (nullaryIndex D a))⟩
  · exact ((selectedNullaryOffMinimum_isEmpty D z hz).false a).elim

/-- The whole selected nullary carrier has one solution in each minimal
diagonal class at the minimum, with zero cardinals in the other slots. -/
theorem selectedNullary_class_card (D : Family) (z : Fin 4) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withMinimumCollisions D).moduli 0 ![] z //
      (withMinimumCollisions D).relClass 0 ![] z a = B} =
        if z = 0 ∧ ∃ j : Fin 3, trineDiagonalBasis j = B then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simpa only [true_and] using card_diagonal (nullaryIndex D) _ (nullaryIndex_class D) B
  · let := selectedNullaryOffMinimum_isEmpty D z hz
    rw [ite_eq_right (fun h ↦ hz h.1)]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- The local nullary group-ring count uses only finiteness of its own slot. -/
def actualNullaryCount (D : Family) (z : Fin 4) :
    AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  letI := selectedNullary_finite D z
  modTwoClassCount ((withMinimumCollisions D).relClass 0 ![] z)

theorem actualNullaryCount_eq (D : Family) (z : Fin 4) :
    actualNullaryCount D z = if z = 0 then diagonalClassSum else 0 := by
  let := selectedNullary_finite D z
  by_cases hz : z = 0
  · subst z
    rw [ite_eq_left rfl, actualNullaryCount, diagonalClassSum]
    calc
      _ = modTwoClassCount trineDiagonalBasis :=
        PSS.classCount_equiv (nullaryIndex D) _ _ (nullaryIndex_class D)
      _ = _ := by
        unfold modTwoClassCount
        rw [Subsingleton.elim (Fintype.ofFinite (Fin 3)) (inferInstance : Fintype (Fin 3))]
  · let := selectedNullaryOffMinimum_isEmpty D z hz
    simp [actualNullaryCount, modTwoClassCount, hz]

theorem selectedPaperNullaryCoeff (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) (z : Fin 4) :
    ((withMinimumCollisions D).counts hf).singleCoeff ![] z = actualNullaryCount D z := by
  rfl

/-- The actual local nullary operation vanishes after Laurent specialization,
using the same ambient lift and weight relation as the selected unary count. -/
theorem actualNullaryLaurent_eq_zero (D : Family) {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ j, ((q j : K)⁻¹) = 0) (z : Fin 4) :
    weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent (actualNullaryCount D z) = 0 := by
  rw [actualNullaryCount_eq]
  split
  · exact diagonalClassSum_weight_zero β hq
  · exact map_zero _

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
