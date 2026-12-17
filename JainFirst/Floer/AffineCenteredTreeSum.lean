module

public import JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineCenteredTreeRegions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! The finite additive tree sum restricts to the selected centered region. -/

public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.NativeInterface.V2.DomainTree

variable {O X G : Type} [AddCommGroup G] (T : DomainTree O) (hT : T.Valid)
  (outer inner : Fin T.edges → Set X)

include hT in
/-- The inner collars met by a point give one rooted path. The parent and
child terms telescope, including on the overlap with the next outer collar. -/
theorem rootedCollarRegion_telescope (hIO : ∀ e, inner e ⊆ outer e)
    (hNested : ∀ e f, T.parent f = e.succ → outer f ⊆ inner e)
    (hSiblings : ∀ e f, T.parent e = T.parent f → e ≠ f → Disjoint (outer e) (outer f))
    (F : Fin (T.edges + 1) → G) (N : Fin T.edges → G) {y : X}
    (hRoot : ∀ e, y ∈ outer e → F (T.parent e) = N e)
    (hExterior : ∀ e, y ∉ inner e → F e.succ = N e)
    (v : Fin (T.edges + 1)) (hv : y ∈ T.rootedCollarRegion outer inner v) :
    F 0 + ∑ e, (F e.succ - N e) = F v := by
  classical
  let W := (Finset.univ : Finset (Fin T.edges)).filter (fun e ↦ y ∈ inner e)
  let A := insert (0 : Fin (T.edges + 1)) (W.image Fin.succ)
  have hW (e : Fin T.edges) : e ∈ W ↔ y ∈ inner e := by simp [W]
  have h0 : (0 : Fin (T.edges + 1)) ∈ A := Finset.mem_insert_self _ _
  let hA : A.Nonempty := ⟨0,h0⟩
  let m := A.max' hA
  have hm : m ∈ A := Finset.max'_mem _ _
  have hChildMem (e : Fin T.edges) (he : e ∈ W) : e.succ ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)
  have hParentMem (e : Fin T.edges) (he : y ∈ outer e) : T.parent e ∈ A := by
    rcases Fin.eq_zero_or_eq_succ (T.parent e) with h | ⟨f,h⟩
    · rwa [h]
    · rw [h]
      exact hChildMem f ((hW f).mpr (hNested f e h he))
  have hChildInj : Set.InjOn (Fin.succ : Fin T.edges → Fin (T.edges + 1)) W := (Fin.succ_injective _).injOn
  have hParentInj : Set.InjOn T.parent W := by
    intro e he f hf hpar
    by_contra hn
    exact Set.disjoint_left.mp (hSiblings e f hpar hn)
      (hIO e ((hW e).mp he)) (hIO f ((hW f).mp hf))
  have hTarget : A.erase 0 = W.image Fin.succ := by
    unfold A
    apply Finset.erase_insert
    intro h
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp h
    exact e.succ_ne_zero he
  have hParSub : W.image T.parent ⊆ A.erase m := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    have heM : e.succ ≤ m := Finset.le_max' _ _ (hChildMem e he)
    refine Finset.mem_erase.mpr ⟨?_,hParentMem e (hIO e ((hW e).mp he))⟩
    intro heq
    exact (hT.2.1 e).not_ge (heq.symm ▸ heM)
  have hCard : (A.erase m).card = (W.image T.parent).card := by
    rw [Finset.card_erase_of_mem hm, ← Finset.card_erase_of_mem h0, hTarget,
      Finset.card_image_of_injOn hChildInj, Finset.card_image_of_injOn hParentInj]
  have hParents : W.image T.parent = A.erase m := Finset.eq_of_subset_of_card_le hParSub hCard.le
  have hTerminal {a : Fin (T.edges + 1)} (ha : a ∈ A)
      (hNoChild : ∀ e, T.parent e = a → y ∉ inner e) : a = m := by
    by_contra hne
    have hErase : a ∈ A.erase m := Finset.mem_erase.mpr ⟨hne,ha⟩
    rw [← hParents] at hErase
    obtain ⟨e,he,hea⟩ := Finset.mem_image.mp hErase
    exact hNoChild e hea ((hW e).mp he)
  have hValue : F m = F v := by
    by_cases hAv : v ∈ A
    · rw [hTerminal hAv hv.2]
    · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨e,rfl⟩
      · exact (hAv h0).elim
      have hOut : y ∈ outer e := by simpa only [incomingCollar_succ] using hv.1
      have hNo : y ∉ inner e := fun he ↦ hAv (hChildMem e ((hW e).mpr he))
      have hNoChild (f : Fin T.edges) (hf : T.parent f = T.parent e) : y ∉ inner f := by
        intro hf'
        by_cases heq : f = e
        · exact hNo (heq ▸ hf')
        · exact Set.disjoint_left.mp (hSiblings f e hf heq) (hIO f hf') hOut
      have hMax := hTerminal (hParentMem e hOut) hNoChild
      rw [← hMax, hRoot e hOut, hExterior e hNo]
  have hSum : (∑ e, (F e.succ - N e)) = ∑ e ∈ W, (F e.succ - F (T.parent e)) := by
    calc
      _ = ∑ e ∈ W, (F e.succ - N e) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ W)
        intro e _ he
        exact sub_eq_zero.mpr (hExterior e (fun h ↦ he ((hW e).mpr h)))
      _ = _ := Finset.sum_congr rfl fun e he ↦ by rw [hRoot e (hIO e ((hW e).mp he))]
  rw [hSum, Finset.sum_sub_distrib, ← Finset.sum_image hChildInj, ← Finset.sum_image hParentInj,
    ← hTarget, hParents, ← add_sub_assoc, Finset.add_sum_erase _ F h0,
    ← Finset.add_sum_erase _ F hm, add_sub_cancel_right, hValue]

end JainFirst.NativeInterface.V2.DomainTree
