module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnaryCarrier
public import JainFirst.PaperFaithful.Pearl2.TopUnaryAssembly
import all JainFirst.PaperFaithful.Pearl2.TopUnaryAssembly
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection

/-! The literal middle unary slot in the selected minimum-boundary family. -/

public noncomputable section

open TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

open RoundUnary FirstUnaryOperationSelection FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)

local notation "U" => withRoundUnary D
local notation "δ" => withRoundUnaryDiscs D discs
local notation "C" => withCollisionEntries U δ

private def middleRoundEquiv : RigidFibre 2 1 ≃ (withPureLowArity U δ).moduli 1 ![2] 1 where
  toFun a := .inr ⟨a, fun _ ↦ TopUnary.discs_filtered_ne_nil a.2.val⟩
  invFun
    | .inl a => ((by decide : (2 : ℕ) + 1 ≠ 1) a.property).elim
    | .inr a => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => ((by decide : (2 : ℕ) + 1 ≠ 1) a.property).elim
    | .inr _ => rfl

private def middleOtherEquiv :
    (withLocalEntries U δ).moduli 1 ![2] 1 ≃ (withPureLowArity U δ).moduli 1 ![2] 1 :=
  otherEntryEquiv (withPureLowArity U δ) 1 ![2] 1
    (fun h ↦ one_ne_zero h.2.1)

/-- The six actual configurations exhaust the middle slot used by the
same operation selection as the minimum and upper results. -/
def middleAssemblyEquiv : Fin 3 × Bool ≃ (C).moduli 1 ![2] 1 :=
  rigidMiddleEquiv.trans ((middleRoundEquiv D discs).trans
    ((middleOtherEquiv D discs).symm.trans (unaryModuliEquiv U δ rfl ![2] 1)))

theorem middleAssemblyEquiv_class (j : Fin 3 × Bool) :
    (C).relClass 1 ![2] 1 (middleAssemblyEquiv D discs j) = trineDiagonalBasis j.1 := by
  change (rigidMiddleEquiv j).2.val.relClass = trineDiagonalBasis j.1
  exact rigidMiddleEquiv_class j

theorem middleAssembly_card : Nat.card ((C).moduli 1 ![2] 1) = 6 :=
  (Nat.card_congr (middleAssemblyEquiv D discs).symm).trans (by simp)

theorem middleAssembly_class_card (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {u : (C).moduli 1 ![2] 1 // (C).relClass 1 ![2] 1 u = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 2 else 0 := by
  let e := (middleAssemblyEquiv D discs).subtypeEquiv
    (p := fun j ↦ trineDiagonalBasis j.1 = B)
    (q := fun a ↦ (C).relClass 1 ![2] 1 a = B)
    (fun j ↦ by rw [middleAssemblyEquiv_class])
  rw [← Nat.card_congr e]
  by_cases hB : ∃ i : Fin 3, trineDiagonalBasis i = B
  · rw [ite_eq_left hB]
    obtain ⟨i, hi⟩ := hB
    let eB : Bool ≃ {j : Fin 3 × Bool // trineDiagonalBasis j.1 = B} :=
      ⟨fun b ↦ ⟨⟨i, b⟩, hi⟩, fun j ↦ j.val.2, fun _ ↦ rfl,
        fun j ↦ Subtype.ext (Prod.ext (trineDiagonalBasis.injective (hi.trans j.property.symm)) rfl)⟩
    exact (Nat.card_congr eB.symm).trans (by simp)
  · rw [ite_eq_right hB]
    let : IsEmpty {j : Fin 3 × Bool // trineDiagonalBasis j.1 = B} :=
      ⟨fun j ↦ hB ⟨j.val.1, j.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Every full integral class cancels in the actual mod-two middle coefficient. -/
theorem middleAssembly_class_parity (B : IntegralTrineRelativeSecondHomology) :
    (Nat.card {u : (C).moduli 1 ![2] 1 // (C).relClass 1 ![2] 1 u = B} : ZMod 2) = 0 := by
  rw [middleAssembly_class_card]
  split
  · exact CharTwo.two_eq_zero (R := ZMod 2)
  · rfl

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
