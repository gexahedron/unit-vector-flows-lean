module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCompleteCounts
public import JainFirst.Floer.ModuliCount
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary

/-! The complete integral-class cardinals of the actual unary operation selector. -/

public noncomputable section

open Function
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem no_positive_in_slot {i z : Fin 4} (hd : i.val ≠ z.val + 1) (hh : ¬ (i = 3 ∧ z = 0)) :
    IsEmpty (RigidFibre i z) :=
  ⟨fun a ↦ (rigidFibre_support a).elim (fun h ↦ hd h.2.1) (fun h ↦ hh ⟨h.2.1, h.2.2.1⟩)⟩

private theorem no_positive_in_ascending {i z : Fin 4} (h : i.val + 1 = z.val) :
    IsEmpty (RigidFibre i z) :=
  no_positive_in_slot (by omega) (fun ⟨hi, hz⟩ ↦ by
    rw [hi, hz] at h
    exact (by decide : (3 : ℕ) + 1 ≠ 0) h)

private def ascendingEquiv (D : Family) (i z : Fin 4) (h : i.val + 1 = z.val) :
    (withAdaptivePureUnary D).moduli 1 ![i] z ≃ PureUnary i z where
  toFun
    | .inl a => a.val
    | .inr a => ((no_positive_in_ascending h).false a).elim
  invFun a := .inl ⟨a, h⟩
  left_inv
    | .inl _ => rfl
    | .inr a => ((no_positive_in_ascending h).false a).elim
  right_inv _ := rfl

private theorem ascending_class (D : Family) (i z : Fin 4) (h : i.val + 1 = z.val)
    (a : (withAdaptivePureUnary D).moduli 1 ![i] z) :
    (withAdaptivePureUnary D).relClass 1 ![i] z a = 0 := by
  cases a with
  | inl _ => rfl
  | inr a => exact ((no_positive_in_ascending h).false a).elim

private theorem not_supported_empty (D : Family) {i z : Fin 4}
    (hu : i.val + 1 ≠ z.val) (hd : i.val ≠ z.val + 1) (hh : ¬ (i = 3 ∧ z = 0)) :
    IsEmpty ((withAdaptivePureUnary D).moduli 1 ![i] z) :=
  ⟨fun a ↦ match a with
    | .inl a => hu a.property
    | .inr a => (no_positive_in_slot hd hh).false a⟩

private def middleEquiv (D : Family) : (withAdaptivePureUnary D).moduli 1 ![2] 1 ≃ Fin 3 × Bool :=
  (positiveDescendingEquiv D 2 1 (by decide)).trans (middleEntryEquiv D).symm

private theorem middleEquiv_class (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![2] 1) :
    (withAdaptivePureUnary D).relClass 1 ![2] 1 a = trineDiagonalBasis (middleEquiv D a).1 := by
  have h := middleEntryEquiv_class D (middleEquiv D a)
  have he : middleEntryEquiv D (middleEquiv D a) = positiveDescendingEquiv D 2 1 (by decide) a :=
    (middleEntryEquiv D).apply_symm_apply _
  rw [he, positiveDescendingEquiv_class] at h
  exact h

private def topEquiv (D : Family) : (withAdaptivePureUnary D).moduli 1 ![3] 2 ≃ Fin 3 :=
  (positiveDescendingEquiv D 3 2 (by decide)).trans (topEntryEquiv D).symm

private theorem topEquiv_class (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![3] 2) :
    (withAdaptivePureUnary D).relClass 1 ![3] 2 a = trineDiagonalBasis (topEquiv D a) := by
  have h := topEntryEquiv_class D (topEquiv D a)
  have he : topEntryEquiv D (topEquiv D a) = positiveDescendingEquiv D 3 2 (by decide) a :=
    (topEntryEquiv D).apply_symm_apply _
  rw [he, positiveDescendingEquiv_class] at h
  exact h

private theorem card_product_diagonal {A T : Type} (e : A ≃ Fin 3 × T)
    (label : A → IntegralTrineRelativeSecondHomology)
    (h : ∀ a, label a = trineDiagonalBasis (e a).1) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : A // label a = B} =
      if ∃ j : Fin 3, trineDiagonalBasis j = B then Nat.card T else 0 := by
  let eq := e.subtypeEquiv (p := fun a ↦ label a = B)
    (q := fun a ↦ trineDiagonalBasis a.1 = B) (fun a ↦ by rw [h a])
  rw [Nat.card_congr eq]
  by_cases hb : ∃ j : Fin 3, trineDiagonalBasis j = B
  · obtain ⟨j, hj⟩ := hb
    rw [ite_eq_left ⟨j, hj⟩]
    exact Nat.card_congr
      ⟨fun a ↦ a.val.2, fun x ↦ ⟨(j, x), hj⟩, fun a ↦ Subtype.ext
        (Prod.ext (trineDiagonalBasis.injective (hj.trans a.property.symm)) rfl), fun _ ↦ rfl⟩
  · let : IsEmpty {a : Fin 3 × T // trineDiagonalBasis a.1 = B} := ⟨fun a ↦ hb ⟨a.val.1, a.property⟩⟩
    rw [ite_eq_right hb]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem card_diagonal {A : Type} (e : A ≃ Fin 3)
    (label : A → IntegralTrineRelativeSecondHomology)
    (h : ∀ a, label a = trineDiagonalBasis (e a)) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : A // label a = B} = if ∃ j : Fin 3, trineDiagonalBasis j = B then 1 else 0 := by
  let e₁ : Fin 3 ≃ Fin 3 × PUnit := ⟨fun j ↦ (j, PUnit.unit), Prod.fst, fun _ ↦ rfl,
    fun a ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩
  simpa using card_product_diagonal (e.trans e₁) label h B

private theorem ascending_class_card (D : Family) (i z : Fin 4) (h : i.val + 1 = z.val)
    (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
      (withAdaptivePureUnary D).relClass 1 ![i] z a = B} = if B = 0 then 2 else 0 := by
  by_cases hB : B = 0
  · subst B
    rw [ite_eq_left rfl]
    let e : {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
        (withAdaptivePureUnary D).relClass 1 ![i] z a = 0} ≃ (withAdaptivePureUnary D).moduli 1 ![i] z :=
      ⟨Subtype.val, fun a ↦ ⟨a, ascending_class D i z h a⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    exact (Nat.card_congr (e.trans (ascendingEquiv D i z h))).trans (pureUnary_card i z h)
  · let : IsEmpty {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
      (withAdaptivePureUnary D).relClass 1 ![i] z a = B} :=
      ⟨fun a ↦ hB (a.property.symm.trans (ascending_class D i z h a.val))⟩
    rw [ite_eq_right hB]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem descending_indices {i z : Fin 4} (h : i.val = z.val + 1) :
    i = 1 ∧ z = 0 ∨ i = 2 ∧ z = 1 ∨ i = 3 ∧ z = 2 := by
  have hz := z.isLt
  have hi := i.isLt
  have hr : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by omega
  rcases hr with hr | hr | hr
  · exact Or.inl ⟨Fin.ext (by omega), Fin.ext hr⟩
  · exact Or.inr (Or.inl ⟨Fin.ext (by omega), Fin.ext hr⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext (by omega), Fin.ext hr⟩)

theorem actualUnary_slot_finite (D : Family) (i z : Fin 4) :
    Finite ((withAdaptivePureUnary D).moduli 1 ![i] z) := by
  by_cases hu : i.val + 1 = z.val
  · let : Finite (PureUnary i z) := Nat.finite_of_card_ne_zero (by rw [pureUnary_card i z hu]; decide)
    exact Finite.of_equiv _ (ascendingEquiv D i z hu).symm
  by_cases hd : i.val = z.val + 1
  · rcases descending_indices hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finite.of_equiv _ (adaptiveFirstIndex D).symm
    · exact Finite.of_equiv _ (middleEquiv D).symm
    · exact Finite.of_equiv _ (topEquiv D).symm
  by_cases hh : i = 3 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hh
    exact completeHighUnary_finite D
  · let : IsEmpty ((withAdaptivePureUnary D).moduli 1 ![i] z) := not_supported_empty D hu hd hh
    infer_instance

/-- This is the exact class-basis table before reducing whole cardinalities modulo two. -/
def actualUnaryClassTable (i z : Fin 4) (B : IntegralTrineRelativeSecondHomology) : ℕ :=
  if i.val + 1 = z.val then
    if B = 0 then 2 else 0
  else if i.val = z.val + 1 then
    if ∃ j : Fin 3, trineDiagonalBasis j = B then (if i = 2 then 2 else 1) else 0
  else if i = 3 ∧ z = 0 then
    if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
        trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
        trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0
  else 0

theorem class_card_actualUnaryClassTable (D : Family) (i z : Fin 4) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
      (withAdaptivePureUnary D).relClass 1 ![i] z a = B} = actualUnaryClassTable i z B := by
  by_cases hu : i.val + 1 = z.val
  · rw [actualUnaryClassTable, ite_eq_left hu]
    exact ascending_class_card D i z hu B
  rw [actualUnaryClassTable, ite_eq_right hu]
  by_cases hd : i.val = z.val + 1
  · rw [ite_eq_left hd]
    rcases descending_indices hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [ite_eq_right (by decide : (1 : Fin 4) ≠ 2)] using
        card_diagonal (adaptiveFirstIndex D) _ (adaptiveFirstIndex_class D) B
    · have hb : Nat.card Bool = 2 := by simp
      simpa [hb] using card_product_diagonal (middleEquiv D) _ (middleEquiv_class D) B
    · simpa only [ite_eq_right (by decide : (3 : Fin 4) ≠ 2)] using
        card_diagonal (topEquiv D) _ (topEquiv_class D) B
  rw [ite_eq_right hd]
  by_cases hh : i = 3 ∧ z = 0
  · rw [ite_eq_left hh]
    obtain ⟨rfl, rfl⟩ := hh
    exact completeHighUnary_class_card D B
  · rw [ite_eq_right hh]
    let : IsEmpty ((withAdaptivePureUnary D).moduli 1 ![i] z) := not_supported_empty D hu hd hh
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false

theorem minimumSelection_unary_slot_finite (D : Family) (i z : Fin 4) :
    Finite ((withMinimumCollisions D).moduli 1 ![i] z) := by
  let := actualUnary_slot_finite D i z
  exact Finite.of_equiv _ (unaryEquiv D ![i] z)

theorem minimumSelection_unary_class_card_table (D : Family) (i z : Fin 4)
    (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withMinimumCollisions D).moduli 1 ![i] z //
      (withMinimumCollisions D).relClass 1 ![i] z a = B} = actualUnaryClassTable i z B := by
  let e := (unaryEquiv D ![i] z).subtypeEquiv
    (p := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![i] z a = B)
    (q := fun a ↦ (withMinimumCollisions D).relClass 1 ![i] z a = B)
    (fun a ↦ by rw [unaryEquiv_class])
  exact (Nat.card_congr e.symm).trans (class_card_actualUnaryClassTable D i z B)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum


namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary JainFirst.Floer

/-- The complete integral-class group-ring count in an actual unary slot of
the field also used by the compactified minimum boundary. -/
def actualUnaryCount (D : Family) (i z : Fin 4) :
    AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  letI := minimumSelection_unary_slot_finite D i z
  modTwoClassCount ((withMinimumCollisions D).relClass 1 ![i] z)

theorem actualUnaryCount_coeff (D : Family) (i z : Fin 4) (B : IntegralTrineRelativeSecondHomology) :
    (actualUnaryCount D i z).coeff B = (actualUnaryClassTable i z B : ZMod 2) := by
  let := minimumSelection_unary_slot_finite D i z
  unfold actualUnaryCount
  rw [modTwoClassCount_apply, minimumSelection_unary_class_card_table]

theorem actualUnaryCount_eq_zero_of_off_support (D : Family) (i z : Fin 4)
    (h : ¬ ((i = 1 ∧ z = 0) ∨ (i = 3 ∧ z = 2) ∨ (i = 3 ∧ z = 0))) :
    actualUnaryCount D i z = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [actualUnaryCount_coeff]
  change (actualUnaryClassTable i z B : ZMod 2) = 0
  unfold actualUnaryClassTable
  by_cases hu : i.val + 1 = z.val
  · rw [ite_eq_left hu]
    split <;> decide
  rw [ite_eq_right hu]
  by_cases hd : i.val = z.val + 1
  · rw [ite_eq_left hd]
    have hi : i = 2 := by
      rcases descending_indices hd with ha | ha | ha
      · exact (h (Or.inl ha)).elim
      · exact ha.1
      · exact (h (Or.inr (Or.inl ha))).elim
    rw [ite_eq_left hi]
    split <;> decide
  rw [ite_eq_right hd, ite_eq_right (fun ha ↦ h (Or.inr (Or.inr ha)))]
  decide

/-- The count matrix on the actual complete unary carrier squares to zero
class by class. -/
theorem actualUnaryCount_comp_zero (D : Family) (i z : Fin 4) :
    ∑ j : Fin 4, actualUnaryCount D i j * actualUnaryCount D j z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : ((i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0))
  · have h : j = 0 ∨ j = 2 := hj.elim (fun x ↦ Or.inl x.2)
      fun hh ↦ hh.elim (fun x ↦ Or.inr x.2) (fun x ↦ Or.inl x.2)
    have h₂ : ¬ ((j = 1 ∧ z = 0) ∨ (j = 3 ∧ z = 2) ∨ (j = 3 ∧ z = 0)) := by
      rcases h with rfl | rfl <;> simp
    rw [actualUnaryCount_eq_zero_of_off_support D j z h₂, mul_zero]
  · rw [actualUnaryCount_eq_zero_of_off_support D i j hj, zero_mul]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
