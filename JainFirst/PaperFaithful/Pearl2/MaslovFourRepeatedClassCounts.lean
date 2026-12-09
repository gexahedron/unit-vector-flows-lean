module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourRepeatedDiagonalExclusion
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighAssembly
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnarySupport
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighAssembly

/-! The full actual high unary counts in the three repeated diagonal labels. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem repeatedSlot_is_twoDisc (D : Family) (i : Fin 3)
    (a : (withAdaptivePureUnary D).moduli 1 ![3] 0)
    (h : (withAdaptivePureUnary D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i) :
    hasTwoDiscs D a := by
  cases a with
  | inl a => exact ((by decide : (3 : ℕ) + 1 ≠ 0) a.property).elim
  | inr a =>
    obtain ⟨n, s, hs⟩ := a
    have hl := (rigidFibre_support (⟨n, s, hs⟩ : RigidFibre 3 0)).resolve_left
      (fun e ↦ (by decide : (3 : ℕ) ≠ 0 + 1) e.2.1)
    have hle : n ≤ 1 := hl.2.2.2
    interval_cases n
    · exact (highOneDisc_ne_repeated_diagonal ⟨s, hs⟩ i h).elim
    · rfl

private def repeatedSlotEquiv (D : Family) (i : Fin 3) :
    {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} ≃
    {a : {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a.val = trineDiagonalBasis i + trineDiagonalBasis i} where
  toFun a := ⟨⟨a.val, repeatedSlot_is_twoDisc D i a.val a.property⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private theorem mixed_ne_repeated {i j : Fin 3} (hij : i ≠ j) (k : Fin 3) :
    trineDiagonalBasis i + trineDiagonalBasis j ≠ trineDiagonalBasis k + trineDiagonalBasis k := by
  intro h
  have he := congrArg (fun B ↦ trineIntersection B i) h
  simp only [map_add, trineIntersection_trineDiagonalBasis, Pi.add_apply, Pi.single_apply,
    ite_true, ite_eq_right hij, add_zero] at he
  by_cases hk : i = k <;> simp [hk] at he

private theorem repeated_eq_iff (i : Fin 3) :
    trineDiagonalBasis 1 + trineDiagonalBasis 1 = trineDiagonalBasis i + trineDiagonalBasis i ↔ i = 1 := by
  constructor
  · intro h
    by_contra hi
    have he := congrArg (fun B ↦ trineIntersection B i) h
    simp [hi] at he
  · rintro rfl
    rfl

/-- In each repeated diagonal class this counts the entire actual high entry,
including every allowed number of ordered positive discs. -/
theorem highUnary_repeated_class_card (D : Family) (i : Fin 3) :
    Nat.card {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} =
      if i = 1 then 1 else 0 := by
  rw [Nat.card_congr (repeatedSlotEquiv D i), selectedHighTwoDisc_class_card]
  simp only [mixed_ne_repeated (by decide : (1 : Fin 3) ≠ 0),
    mixed_ne_repeated (by decide : (2 : Fin 3) ≠ 1), false_or, or_false, repeated_eq_iff]

theorem highUnary_repeated_class_finite (D : Family) (i : Fin 3) :
    Finite {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} := by
  let : Finite HighTwoDisc := Nat.finite_of_card_ne_zero (by rw [highTwoDisc_card]; decide)
  let : Finite {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} :=
    Finite.of_equiv _ (selectedHighTwoDiscEquiv D)
  exact Finite.of_equiv _ (repeatedSlotEquiv D i).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
