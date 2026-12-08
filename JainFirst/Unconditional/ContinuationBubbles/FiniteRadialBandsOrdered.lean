module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsNative
public import Mathlib.Data.Finset.Sort

/-! Fin-indexed ordered representatives of the occupied annular bands.
The chain contains the literal two chosen endpoints and no hidden
old distance between any consecutive pair. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

/-- Finite enumeration by physical radius ratio. The input B is the
finite set of actual occupied representatives between the two chosen
end widths, inclusive. Every consecutive pair is a true gap among
those representatives. -/
theorem exists_fin_ordered_radial_bands
    {J : Type*} (r : J → ℕ → ℝ) (B : Finset J)
    (hNZ : ∀ j ∈ B, ∀ᶠ n in atTop, r j n ≠ 0)
    (hTotal : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → RadialBelow (r i) (r j) ∨ RadialBelow (r j) (r i))
    {lo hi : J} (hlo : lo ∈ B) (hhi : hi ∈ B)
    (hMin : ∀ j ∈ B, j ≠ lo → RadialBelow (r lo) (r j))
    (hMax : ∀ j ∈ B, j ≠ hi → RadialBelow (r j) (r hi)) :
    ∃ (m : ℕ) (e : Fin (m+1) → J), Injective e ∧
      (∀ j, j ∈ B ↔ ∃ i, e i = j) ∧ e 0 = lo ∧ e (Fin.last m) = hi ∧
      (∀ i j, i < j → RadialBelow (r (e i)) (r (e j))) ∧
      (∀ i : Fin m, ¬∃ j ∈ B,
        RadialBelow (r (e i.castSucc)) (r j) ∧ RadialBelow (r j) (r (e i.succ))) := by
  classical
  let T := {j // j ∈ B}
  have hIrrefl (j : J) (hj : j ∈ B) : ¬ RadialBelow (r j) (r j) := fun h ↦
    h.not_comparable (radialComparable_refl (hNZ j hj))
  have hAsym {i j : J} (hi : i ∈ B) (hj : j ∈ B)
      (h₁ : RadialBelow (r i) (r j)) (h₂ : RadialBelow (r j) (r i)) : False :=
    hIrrefl i hi (radialBelow_trans (hNZ j hj) (hNZ i hi) h₁ h₂)
  let rr (i j : T) := i = j ∨ RadialBelow (r i) (r j)
  let _ : Fintype T := Fintype.ofFinset B (fun _ ↦ Iff.rfl)
  let _ : DecidableRel rr := Classical.decRel _
  let _ : IsTrans T rr := ⟨by
    intro i j k h₁ h₂
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (radialBelow_trans (hNZ j j.2) (hNZ k k.2) h₁ h₂)⟩
  let _ : Std.Antisymm rr := ⟨by
    intro i j h₁ h₂
    rcases h₁ with h | h₁
    · exact h
    rcases h₂ with h | h₂
    · exact h.symm
    · exact (hAsym i.2 j.2 h₁ h₂).elim⟩
  let _ : Std.Total rr := ⟨by
    intro i j
    by_cases h : i = j
    · exact .inl (.inl h)
    rcases hTotal i i.2 j j.2 (fun he ↦ h (Subtype.ext he)) with h' | h'
    · exact .inl (.inr h')
    · exact .inr (.inr h')⟩
  let JJ : Finset T := Finset.univ
  let l : List T := JJ.sort rr
  have hl : l.Pairwise rr := JJ.pairwise_sort rr
  have hND : l.Nodup := JJ.sort_nodup rr
  have hAll (x : T) : x ∈ l := (JJ.mem_sort rr).2 (Finset.mem_univ _)
  have hLen : 0 < l.length := List.length_pos_of_mem (hAll ⟨lo,hlo⟩)
  let m := l.length - 1
  have hLen' : m+1 = l.length := by dsimp [m]; omega
  let E (i : Fin (m+1)) : T := l.get (Fin.cast hLen' i)
  let e (i : Fin (m+1)) : J := (E i).1
  have hinj : Injective e := by
    intro i j h
    have h' : E i = E j := Subtype.ext h
    exact Fin.cast_injective _ (hND.injective_get h')
  have hMem (j : J) : j ∈ B ↔ ∃ i, e i = j := by
    constructor
    · intro hj
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hAll ⟨j,hj⟩)
      refine ⟨Fin.cast hLen'.symm i,?_⟩
      simpa only [e,E,Fin.cast_cast,Fin.cast_eq_self] using congrArg Subtype.val hi
    · rintro ⟨i,rfl⟩
      exact (E i).2
  have hLT (i j : Fin (m+1)) (hij : i < j) : RadialBelow (r (e i)) (r (e j)) := by
    rcases hl.rel_get_of_lt (show Fin.cast hLen' i < Fin.cast hLen' j from hij) with hEq | hLt
    · exact ((ne_of_lt hij) (hinj (congrArg Subtype.val hEq))).elim
    · exact hLt
  have hFirst : e 0 = lo := by
    obtain ⟨i,hi⟩ := (hMem lo).1 hlo
    by_cases he : i = 0
    · simpa only [he] using hi
    have hiLt : (0 : Fin (m+1)) < i := Fin.pos_iff_ne_zero.2 he
    have hNot : e 0 ≠ lo := fun h ↦ he (hinj (hi.trans h.symm))
    have h := hLT 0 i hiLt
    rw [hi] at h
    exact (hAsym (E 0).2 hlo h (hMin _ (E 0).2 hNot)).elim
  have hLast : e (Fin.last m) = hi := by
    obtain ⟨i,hi'⟩ := (hMem hi).1 hhi
    by_cases he : i = Fin.last m
    · simpa only [he] using hi'
    have hiLt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last _) he
    have hNot : e (Fin.last m) ≠ hi := fun h ↦ he (hinj (hi'.trans h.symm))
    have h := hLT i (Fin.last m) hiLt
    rw [hi'] at h
    exact (hAsym hhi (E (Fin.last m)).2 h (hMax _ (E (Fin.last m)).2 hNot)).elim
  refine ⟨m,e,hinj,hMem,hFirst,hLast,hLT,?_⟩
  intro i
  rintro ⟨j,hj,hLo,hHi⟩
  obtain ⟨k,hk⟩ := (hMem j).1 hj
  have hleft : i.castSucc < k := by
    rcases lt_trichotomy i.castSucc k with h | h | h
    · exact h
    · exact (hIrrefl j hj (by simpa only [h,hk] using hLo)).elim
    · have h' := hLT k i.castSucc h
      rw [hk] at h'
      exact (hAsym (E i.castSucc).2 hj hLo h').elim
  have hright : k < i.succ := by
    rcases lt_trichotomy k i.succ with h | h | h
    · exact h
    · exact (hIrrefl j hj (by simpa only [← h,hk] using hHi)).elim
    · have h' := hLT i.succ k h
      rw [hk] at h'
      exact (hAsym hj (E i.succ).2 hHi h').elim
  have hleft' : i.1 < k.1 := hleft
  have hright' : k.1 < i.1 + 1 := hright
  omega

/-- Actual Fin-ordered chain for the chart widths and old sibling
distances. Only bands between the retained inner and outer widths
appear. Each gap has no nonzero comparable old distance, so finite
composition can use successive indices without reselecting any chart. -/
theorem exists_fin_ordered_native_radial_bands
    {J : Type*} [Fintype J] (a : J → ℕ → ℂ) (inner : J)
    {innerWidth outerWidth : ℕ → ℝ}
    (hIn : ∀ᶠ n in atTop, 0 < innerWidth n) (hOut : ∀ᶠ n in atTop, 0 < outerWidth n)
    (hSeparated : RadialBelow innerWidth outerWidth) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (R : Option (Option J) → Option (Option J))
      (m : ℕ) (e : Fin (m+1) → Option (Option J)),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧ 0 < m ∧ Injective e ∧
      let r := fun j ↦ nativeRadialBandScales a inner innerWidth outerWidth j ∘ τ
      (∀ j, RadialComparable (r j) (r (R j))) ∧
      (∀ i, R (e i) = e i) ∧ e 0 = R none ∧ e (Fin.last m) = R (some none) ∧
      (∀ i j, i < j → RadialBelow (r (e i)) (r (e j))) ∧
      (∀ j, (R j = R none ∨ RadialBelow (r (R none)) (r (R j))) →
        (R j = R (some none) ∨ RadialBelow (r (R j)) (r (R (some none)))) →
        ∃ i, e i = R j) ∧
      ∀ i : Fin m, ∀ d : ℕ → ℝ, (∀ᶠ n in atTop, d n ≠ 0) →
        RadialBelow (r (e i.castSucc)) d → RadialBelow d (r (e i.succ)) →
        ∀ j, RadialBelow (r j) d ∨ RadialBelow d (r j) := by
  classical
  obtain ⟨τ,R,hτ,hστ,hR,_,hOrd,hIdem,hSep,hGap⟩ :=
    exists_native_radial_bands_on_original_refinement a inner hIn hOut hSeparated hσ
  let r := fun j ↦ nativeRadialBandScales a inner innerWidth outerWidth j ∘ τ
  let lo := R none
  let hi := R (some none)
  let B : Finset (Option (Option J)) := Finset.univ.filter fun j ↦
    R j = j ∧ (j = lo ∨ RadialBelow (r lo) (r j)) ∧
      (j = hi ∨ RadialBelow (r j) (r hi))
  have hB (j : Option (Option J)) : j ∈ B ↔ R j = j ∧
      (j = lo ∨ RadialBelow (r lo) (r j)) ∧ (j = hi ∨ RadialBelow (r j) (r hi)) := by
    simp [B]
  have hlo : lo ∈ B := (hB lo).2 ⟨hIdem none,.inl rfl,.inr hSep⟩
  have hhi : hi ∈ B := (hB hi).2 ⟨hIdem (some none),.inr hSep,.inl rfl⟩
  have hNZ (j : Option (Option J)) : ∀ᶠ n in atTop, r j n ≠ 0 := by
    have hP : ∀ᶠ n in atTop, 0 < nativeRadialBandScales a inner innerWidth outerWidth j n := by
      cases j with
      | none => exact hIn
      | some j =>
        cases j with
        | none => exact hOut
        | some j => exact nativeRadialDistance_pos a inner j hIn
    filter_upwards [hτ.tendsto_atTop.eventually hP] with n hn
    exact hn.ne'
  have hTotal (i : Option (Option J)) (hi : i ∈ B) (j : Option (Option J)) (hj : j ∈ B)
      (hij : i ≠ j) : RadialBelow (r i) (r j) ∨ RadialBelow (r j) (r i) := by
    have hi' := ((hB i).1 hi).1
    have hj' := ((hB j).1 hj).1
    have hn : R i ≠ R j := fun h ↦ hij (hi'.symm.trans (h.trans hj'))
    simpa only [hi',hj'] using hOrd i j hn
  obtain ⟨m,e,hInject,hImage,hFirst,hLast,hLT,hNext⟩ :=
    exists_fin_ordered_radial_bands r B (fun j _ ↦ hNZ j) hTotal hlo hhi
      (fun j hj hn ↦ (((hB j).1 hj).2.1).resolve_left hn)
      (fun j hj hn ↦ (((hB j).1 hj).2.2).resolve_left hn)
  have hFixed (i : Fin (m+1)) : R (e i) = e i :=
    ((hB (e i)).1 ((hImage (e i)).2 ⟨i,rfl⟩)).1
  have hm : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    subst m
    have hEq : lo = hi := hFirst.symm.trans hLast
    have h := hSep
    change RadialBelow (r lo) (r hi) at h
    rw [hEq] at h
    exact h.not_comparable (radialComparable_refl (hNZ hi))
  refine ⟨τ,R,m,e,hτ,hστ,hm,hInject,hR,hFixed,hFirst,hLast,hLT,?_,?_⟩
  · intro j hj hj'
    exact (hImage (R j)).1 ((hB (R j)).2 ⟨hIdem j,hj,hj'⟩)
  · intro i d hD hI hJ
    have hNo : ¬∃ k, R k = k ∧ RadialBelow (r (e i.castSucc)) (r k) ∧
        RadialBelow (r k) (r (e i.succ)) := by
      rintro ⟨k,hk,h₁,h₂⟩
      have hLo := ((hB (e i.castSucc)).1 ((hImage _).2 ⟨i.castSucc,rfl⟩)).2.1
      have hHi := ((hB (e i.succ)).1 ((hImage _).2 ⟨i.succ,rfl⟩)).2.2
      have hKlo : RadialBelow (r lo) (r k) := by
        rcases hLo with h | h
        · rw [← h]; exact h₁
        · exact radialBelow_trans (hNZ _) (hNZ _) h h₁
      have hKhi : RadialBelow (r k) (r hi) := by
        rcases hHi with h | h
        · rw [← h]; exact h₂
        · exact radialBelow_trans (hNZ _) (hNZ _) h₂ h
      exact hNext i ⟨k,(hB k).2 ⟨hk,.inr hKlo,.inr hKhi⟩,h₁,h₂⟩
    have hNo' : ¬∃ k, R k = k ∧ RadialBelow (r (R (e i.castSucc))) (r k) ∧
        RadialBelow (r k) (r (R (e i.succ))) := by
      simpa only [hFixed] using hNo
    exact hGap (e i.castSucc) (e i.succ) hNo' d hD
      (by simpa only [hFixed] using hI) (by simpa only [hFixed] using hJ)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_radial_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_radial_bands

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_native_radial_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_native_radial_bands
