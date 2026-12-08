module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsOrdered
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonOrdered
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonGap

/-! Actual interior radial widths: retain the prescribed inner and
outer widths literally, and at every strictly occupied middle band
use the actual distance to one represented physical centre. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

/-- The selected positive radial family has the exact prescribed ends,
all genuine middle widths are literal old-centre distances, and every
adjacent actual gap still excludes all old floored centre distances.
No arbitrary representative replaces a physical sampling radius. -/
theorem exists_fin_ordered_literal_native_radial_widths
    {J : Type*} [Fintype J] (a : J → ℕ → ℂ) (inner : J)
    {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hSep : RadialBelow ε ρ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (sel : ℕ → ℕ) (m : ℕ) (w : Fin (m+1) → ℕ → ℝ)
      (old : InteriorNeckMiddleIndex m → J),
      StrictMono sel ∧ StrictMono (σ ∘ sel) ∧ 0 < m ∧
      (∀ i n, 0 < w i n) ∧ (∀ i, Tendsto (w i) atTop (𝓝 0)) ∧
      w 0 = ε ∘ sel ∧ w (Fin.last m) = ρ ∘ sel ∧
      (∀ i, w i.1 = fun n ↦ dist (a inner (sel n)) (a (old i) (sel n))) ∧
      (∀ i j, i < j → RadialBelow (w i) (w j)) ∧
      ∀ i : Fin m, ∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) →
        RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
        ∀ j, RadialBelow (nativeRadialDistance (fun j ↦ a j ∘ sel) inner j (ε ∘ sel)) d ∨
          RadialBelow d (nativeRadialDistance (fun j ↦ a j ∘ sel) inner j (ε ∘ sel)) := by
  classical
  obtain ⟨τ,R,m,e,hτ,hOrigin,hm,hInject,hClass,hFixed,hE₀,hEL,hOrder,_hCover,hGap⟩ :=
    exists_fin_ordered_native_radial_bands a inner (Eventually.of_forall hε) (Eventually.of_forall hρ) hSep hσ
  let r (j : Option (Option J)) := nativeRadialBandScales a inner ε ρ j ∘ τ
  have hr (j : Option (Option J)) (n : ℕ) : 0 < r j n := by
    cases j with
    | none => exact hε _
    | some j =>
      cases j with
      | none => exact hρ _
      | some j => exact (hε _).trans_le (le_max_right _ _)
  have hNZ (j : Option (Option J)) : ∀ᶠ n in atTop,r j n ≠ 0 :=
    Eventually.of_forall fun n ↦ (hr j n).ne'
  have hEnds : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = m at hh
    omega
  have hOld (i : InteriorNeckMiddleIndex m) : ∃ j : J, e i.1 = some (some j) := by
    have hNone : e i.1 ≠ none := by
      intro h
      have hh : R none = none := by simpa only [h] using hFixed i.1
      exact i.2.1 (hInject (h.trans (hE₀.trans hh).symm))
    have hSomeNone : e i.1 ≠ some none := by
      intro h
      have hh : R (some none) = some none := by simpa only [h] using hFixed i.1
      exact i.2.2 (hInject (h.trans (hEL.trans hh).symm))
    cases h : e i.1 with
    | none => exact (hNone h).elim
    | some j =>
      cases j with
      | none => exact (hSomeNone h).elim
      | some j => exact ⟨j,rfl⟩
  choose old hOldEq using hOld
  let w (i : Fin (m+1)) (n : ℕ) : ℝ :=
    if h : i = 0 then ε (τ n) else if h' : i = Fin.last m then ρ (τ n) else
      dist (a inner (τ n)) (a (old ⟨i,h,h'⟩) (τ n))
  have hW₀ : w 0 = ε ∘ τ := by funext n; simp [w]
  have hWL : w (Fin.last m) = ρ ∘ τ := by funext n; simp [w,hEnds.symm]
  have hWM (i : InteriorNeckMiddleIndex m) :
      w i.1 = fun n ↦ dist (a inner (τ n)) (a (old i) (τ n)) := by
    funext n
    simp [w,i.2.1,i.2.2]
  have hLoComp : RadialComparable (ε ∘ τ) (r (e 0)) := by
    rw [hE₀]
    exact hClass none
  have hHiComp : RadialComparable (ρ ∘ τ) (r (e (Fin.last m))) := by
    rw [hEL]
    exact hClass (some none)
  have hMiddleEq (i : InteriorNeckMiddleIndex m) : w i.1 =ᶠ[atTop] r (e i.1) := by
    have hlt : (0 : Fin (m+1)) < i.1 := Fin.pos_iff_ne_zero.2 i.2.1
    have hRatio : RadialBelow (ε ∘ τ) (r (e i.1)) :=
      radialComparable_below_trans (hNZ _) (hNZ _) hLoComp (hOrder _ _ hlt)
    filter_upwards [hRatio.eventually (Iio_mem_nhds one_pos)] with n hn
    have hLess : ε (τ n) < r (e i.1) n := by
      simpa only [one_mul,Function.comp_apply] using (div_lt_iff₀ (hr (e i.1) n)).1 hn
    have hExact : r (e i.1) n = max (dist (a inner (τ n)) (a (old i) (τ n))) (ε (τ n)) := by
      simp only [r,Function.comp_apply,hOldEq,nativeRadialBandScales,nativeRadialDistance]
    have hFloor : ε (τ n) ≤ dist (a inner (τ n)) (a (old i) (τ n)) := by
      by_contra h
      rw [hExact,max_eq_right (le_of_not_ge h)] at hLess
      exact lt_irrefl _ hLess
    rw [hWM i,hExact,max_eq_left hFloor]
  have hw (i : Fin (m+1)) : ∀ᶠ n in atTop, 0 < w i n := by
    by_cases h0 : i = 0
    · subst i; rw [hW₀]; exact Eventually.of_forall fun n ↦ hε (τ n)
    by_cases hL : i = Fin.last m
    · subst i; rw [hWL]; exact Eventually.of_forall fun n ↦ hρ (τ n)
    exact (hMiddleEq ⟨i,h0,hL⟩).mono fun n hn ↦ hn.symm ▸ hr (e i) n
  have hComp (i : Fin (m+1)) : RadialComparable (w i) (r (e i)) := by
    by_cases h0 : i = 0
    · subst i; rw [hW₀]; exact hLoComp
    by_cases hL : i = Fin.last m
    · subst i; rw [hWL]; exact hHiComp
    refine ⟨1,one_pos,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hMiddleEq ⟨i,h0,hL⟩] with n hn
    rw [hn,div_self (hr (e i) n).ne']
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.2 hw)
  let ν (n : ℕ) := n+N
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  let sel := τ ∘ ν
  let W (i : Fin (m+1)) := w i ∘ ν
  have hW (i : Fin (m+1)) (n : ℕ) : 0 < W i n := hN (ν n) (by dsimp [ν]; omega) i
  have hW0 : W 0 = ε ∘ sel := by simp only [W,hW₀,sel,Function.comp_assoc]
  have hWLast : W (Fin.last m) = ρ ∘ sel := by simp only [W,hWL,sel,Function.comp_assoc]
  have hRep (i : Fin (m+1)) : RadialComparable (W i) (r (e i) ∘ ν) := by
    obtain ⟨a,ha,ht⟩ := hComp i
    exact ⟨a,ha,ht.comp hν.tendsto_atTop⟩
  have hNormOrd : ∀ i j, i < j → RadialBelow (W i) (W j) :=
    native_fin_radial_order_of_actual_comparable_widths e (r := fun j ↦ r j ∘ ν)
      (fun i ↦ hν.tendsto_atTop.eventually (hNZ (e i)))
      (fun i ↦ Eventually.of_forall fun n ↦ (hW i n).ne')
      (fun i j hij ↦ (hOrder i j hij).comp hν.tendsto_atTop) hRep
  have hWlim (i : Fin (m+1)) : Tendsto (W i) atTop (𝓝 0) := by
    by_cases h0 : i = 0
    · rw [h0,hW0]; exact hε₀.comp (hτ.comp hν).tendsto_atTop
    have hL : Tendsto (W (Fin.last m)) atTop (𝓝 0) := hWLast.symm ▸ hρ₀.comp (hτ.comp hν).tendsto_atTop
    by_cases hi : i = Fin.last m
    · simpa only [hi] using hL
    have hs := hNormOrd i (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) hi)
    have h := hs.mul hL
    rw [zero_mul] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (hW (Fin.last m) n).ne'
  refine ⟨sel,m,W,old,hτ.comp hν,hOrigin.comp hν,hm,hW,hWlim,hW0,hWLast,?_,hNormOrd,?_⟩
  · intro i
    funext n
    exact congrFun (hWM i) (ν n)
  · intro i d hd hI hJ j
    have hG (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop,q n ≠ 0)
        (hLo : RadialBelow (r (e i.castSucc) ∘ ν) q) (hHi : RadialBelow q (r (e i.succ) ∘ ν)) :
        ∀ j, RadialBelow (r j ∘ ν) q ∨ RadialBelow q (r j ∘ ν) :=
      native_radial_gap_exclusion_refine r (hr (e i.castSucc)) (hr (e i.succ))
        (hOrder _ _ (by change i.val < i.val+1; omega)) (hGap i) hν hq hLo hHi
    exact native_radial_gap_exclusion_of_actual_comparable_widths (fun j ↦ r j ∘ ν)
      (Eventually.of_forall fun n ↦ (hW i.castSucc n).ne')
      (Eventually.of_forall fun n ↦ (hW i.succ n).ne')
      (hν.tendsto_atTop.eventually (hNZ (e i.succ))) (hRep _) (hRep _) hG d hd hI hJ (some (some j))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_literal_native_radial_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_fin_ordered_literal_native_radial_widths
