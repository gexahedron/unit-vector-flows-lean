module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighCount

/-! The three actual high two-disc configurations lie in distinct integral classes. -/

public noncomputable section

open Function
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev MatchedIndices := {a : Fin 3 × Fin 3 // allowedPair a.1 a.2}

private def toMatchedIndices : (Σ i : Fin 3, Σ j : Fin 3, AdaptiveMatch i j) ≃ MatchedIndices where
  toFun a := ⟨⟨a.1, a.2.1⟩, (adaptiveMatchEquiv _ _ a.2.2).allowedPair⟩
  invFun a := ⟨a.val.1, a.val.2,
    (adaptiveMatchEquiv _ _).symm (matchFromAllowed a.property)⟩
  left_inv a := by
    obtain ⟨i, j, a⟩ := a
    apply congrArg (fun x : AdaptiveMatch i j ↦ (⟨i, j, x⟩ : Σ i, Σ j, AdaptiveMatch i j))
    apply (adaptiveMatchEquiv i j).injective
    rw [Equiv.apply_symm_apply]
    exact Subsingleton.elim _ _
  right_inv a := Subtype.ext (Prod.eta a.val)

private def matchedClass (a : MatchedIndices) : IntegralTrineRelativeSecondHomology :=
  trineDiagonalBasis a.val.1 + trineDiagonalBasis a.val.2

private theorem matchedClass_injective : Injective matchedClass := by
  rintro ⟨⟨i, j⟩, hi⟩ ⟨⟨k, l⟩, hk⟩ h
  change trineDiagonalBasis i + trineDiagonalBasis j = trineDiagonalBasis k + trineDiagonalBasis l at h
  have h₀ := congrArg (fun B ↦ trineIntersection B 0) h
  have h₂ := congrArg (fun B ↦ trineIntersection B 2) h
  simp only [map_add, trineIntersection_trineDiagonalBasis, Pi.add_apply, Pi.single_apply] at h₀ h₂
  apply Subtype.ext
  change (i, j) = (k, l)
  change (i = 1 ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ j = 1) at hi
  change (k = 1 ∧ (l = 0 ∨ l = 1)) ∨ (k = 2 ∧ l = 1) at hk
  rcases hi with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at h₀ <;> norm_num at h₂ <;> rfl

private theorem exists_matchedClass_iff (B : IntegralTrineRelativeSecondHomology) :
    (∃ a : MatchedIndices, matchedClass a = B) ↔
      trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
      trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
      trineDiagonalBasis 2 + trineDiagonalBasis 1 = B := by
  constructor
  · rintro ⟨⟨⟨i, j⟩, h⟩, he⟩
    change trineDiagonalBasis i + trineDiagonalBasis j = B at he
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rintro (h | h | h)
    · exact ⟨⟨(1, 0), Or.inl ⟨rfl, Or.inl rfl⟩⟩, h⟩
    · exact ⟨⟨(1, 1), Or.inl ⟨rfl, Or.inr rfl⟩⟩, h⟩
    · exact ⟨⟨(2, 1), Or.inr ⟨rfl, rfl⟩⟩, h⟩

theorem highTwoDisc_class_card (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : HighTwoDisc // a.val.relClass = B} =
      if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
          trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
          trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0 := by
  let e := toMatchedIndices.symm.trans highTwoDiscEquiv
  have he (a : MatchedIndices) : (e a).val.relClass = matchedClass a := by
    exact highTwoDiscEquiv_class (toMatchedIndices.symm a)
  rw [← Nat.card_congr (e.subtypeEquiv (fun a ↦ by rw [he a]))]
  by_cases h : ∃ a : MatchedIndices, matchedClass a = B
  · rw [ite_eq_left ((exists_matchedClass_iff B).1 h)]
    let : Subsingleton {a : MatchedIndices // matchedClass a = B} :=
      ⟨fun x y ↦ Subtype.ext (matchedClass_injective (x.property.trans y.property.symm))⟩
    obtain ⟨a, ha⟩ := h
    let : Nonempty {a : MatchedIndices // matchedClass a = B} := ⟨⟨a, ha⟩⟩
    exact Nat.card_unique
  · rw [ite_eq_right (fun hB ↦ h ((exists_matchedClass_iff B).2 hB))]
    let : IsEmpty {a : MatchedIndices // matchedClass a = B} := ⟨fun a ↦ h ⟨a.val, a.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
