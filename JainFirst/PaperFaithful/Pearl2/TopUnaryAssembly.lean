module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
public import JainFirst.PaperFaithful.Pearl2.RoundMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.ZeroClass

/-!
# The upper unary operation of the selected round family

The actual maps and rays occupy the complete degree-three to degree-two
slot of the same selected family used for the minimum unary boundary.
-/

public noncomputable section

open TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.TopUnary

open RoundUnary FirstUnaryOperationSelection FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem discs_filtered_ne_nil {i z : Fin 4} {n : ℕ} (a : RoundUnary.String i z n) :
    nonconstantTriangleDiscs a.discs ≠ [] := by
  intro hnil
  have hc : a.relClass = 0 := by
    rw [a.relClass_eq_discs, ← nonconstantTriangleDiscs_sum_class, hnil]
    simp
  have hμ := a.two_le_maslov
  rw [hc, map_zero] at hμ
  norm_num at hμ

section

variable (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)

local notation "U" => withRoundUnary D
local notation "δ" => withRoundUnaryDiscs D discs
local notation "C" => withCollisionEntries U δ

private def topRoundEquiv : RigidFibre 3 2 ≃ (withPureLowArity U δ).moduli 1 ![3] 2 where
  toFun a := .inr ⟨a, fun _ ↦ discs_filtered_ne_nil a.2.val⟩
  invFun
    | .inl a => ((by decide : (3 : ℕ) + 1 ≠ 2) a.property).elim
    | .inr a => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => ((by decide : (3 : ℕ) + 1 ≠ 2) a.property).elim
    | .inr _ => rfl

private def topOtherEquiv :
    (withLocalEntries U δ).moduli 1 ![3] 2 ≃ (withPureLowArity U δ).moduli 1 ![3] 2 :=
  otherEntryEquiv (withPureLowArity U δ) 1 ![3] 2
    (fun h ↦ (by decide : (2 : Fin 4) ≠ 0) h.2.1)

/-- Literal class-labelled enumeration of the actual upper unary slot. -/
def topAssemblyEquiv : Fin 3 ≃ (C).moduli 1 ![3] 2 :=
  rigidTopEquiv.trans ((topRoundEquiv D discs).trans
    ((topOtherEquiv D discs).symm.trans (unaryModuliEquiv U δ rfl ![3] 2)))

theorem topAssemblyEquiv_class (i : Fin 3) :
    (C).relClass 1 ![3] 2 (topAssemblyEquiv D discs i) = trineDiagonalBasis i := by
  change (rigidTopEquiv i).2.val.relClass = trineDiagonalBasis i
  exact rigidTopEquiv_class i

theorem topAssembly_card : Nat.card ((C).moduli 1 ![3] 2) = 3 :=
  (Nat.card_congr (topAssemblyEquiv D discs).symm).trans (by simp)

/-- Each diagonal class contributes one geometric operation, and every
other integral class contributes zero. -/
theorem topAssembly_class_card (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {u : (C).moduli 1 ![3] 2 // (C).relClass 1 ![3] 2 u = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 1 else 0 := by
  let e := (topAssemblyEquiv D discs).subtypeEquiv
    (p := fun i ↦ trineDiagonalBasis i = B)
    (q := fun a ↦ (C).relClass 1 ![3] 2 a = B)
    (fun i ↦ by rw [topAssemblyEquiv_class])
  rw [← Nat.card_congr e]
  by_cases hB : ∃ i : Fin 3, trineDiagonalBasis i = B
  · rw [ite_eq_left hB]
    obtain ⟨i, hi⟩ := hB
    let : Unique {j : Fin 3 // trineDiagonalBasis j = B} :=
      { default := ⟨i, hi⟩
        uniq := fun j ↦ Subtype.ext (trineDiagonalBasis.injective (j.property.trans hi.symm)) }
    exact Nat.card_unique
  · rw [ite_eq_right hB]
    let : IsEmpty {j : Fin 3 // trineDiagonalBasis j = B} := ⟨fun j ↦ hB ⟨j.val, j.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end

end JainFirst.PaperFaithful.Pearl2.TopUnary
