module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsOrdered

/-! Empty-gap exclusion is hereditary also for intermediate probes that
only exist on a later original strict refinement. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

/-- Eventual predicates can be checked on a strict selected range and
off that range separately. -/
theorem eventually_atTop_on_strict_range_and_complement
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {P : ℕ → Prop}
    (hRange : ∀ᶠ n in atTop, P (τ n))
    (hComp : ∀ᶠ n in atTop, n ∉ range τ → P n) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hRange
  filter_upwards [eventually_ge_atTop (τ N),hComp] with n hn hC
  by_cases h : n ∈ range τ
  · obtain ⟨k,rfl⟩ := h
    exact hN k (hτ.le_iff_le.1 hn)
  · exact hC h

/-- Any actual intermediate positive refinement scale has an extension
to the old index, agreeing on every selected term. Only off the chosen
range is a geometric interpolation used. Neither endpoint width is
changed. -/
theorem exists_radial_gap_scale_extension
    {f g d : ℕ → ℝ} (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n)
    (hGap : RadialBelow f g) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hd : ∀ᶠ n in atTop, d n ≠ 0)
    (hLeft : RadialBelow (f ∘ τ) d) (hRight : RadialBelow d (g ∘ τ)) :
    ∃ D : ℕ → ℝ, (∀ n, D (τ n) = d n) ∧ (∀ᶠ n in atTop, D n ≠ 0) ∧
      RadialBelow f D ∧ RadialBelow D g := by
  classical
  let s (n : ℕ) := Real.sqrt (f n/g n)
  let b (n : ℕ) := s n*g n
  have hsP (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (div_pos (hf n) (hg n))
  have hbP (n : ℕ) : 0 < b n := mul_pos (hsP n) (hg n)
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hGap
    simpa only [s,Function.comp_def,Real.sqrt_zero] using h
  have hBL : RadialBelow f b := hs.congr fun n ↦ by
    symm
    apply (div_eq_iff (hbP n).ne').2
    have hs2 : (s n)^2 = f n/g n := Real.sq_sqrt (div_nonneg (hf n).le (hg n).le)
    calc
      _ = (f n/g n)*g n := (div_mul_cancel₀ _ (hg n).ne').symm
      _ = (s n)^2*g n := by rw [hs2]
      _ = s n*b n := by dsimp only [b]; ring
  have hBR : RadialBelow b g := hs.congr fun n ↦ by
    dsimp only [b]
    rw [mul_div_cancel_right₀ _ (hg n).ne']
  let D (n : ℕ) := if h : n ∈ range τ then d h.choose else b n
  have hSame (n : ℕ) : D (τ n) = d n := by
    have h : τ n ∈ range τ := ⟨n,rfl⟩
    change (if h' : τ n ∈ range τ then d h'.choose else b (τ n)) = d n
    rw [dite_eq_left h]
    exact congrArg d (hτ.injective h.choose_spec)
  have hElse (n : ℕ) (h : n ∉ range τ) : D n = b n := by
    change (if h' : n ∈ range τ then d h'.choose else b n) = b n
    exact dite_eq_right h
  have hNZ : ∀ᶠ n in atTop, D n ≠ 0 :=
    eventually_atTop_on_strict_range_and_complement hτ
      (hd.mono fun n hn ↦ by rw [hSame]; exact hn)
      (Eventually.of_forall fun n h ↦ by rw [hElse n h]; exact (hbP n).ne')
  have hDL : RadialBelow f D := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact eventually_atTop_on_strict_range_and_complement hτ
      ((hLeft.eventually (ball_mem_nhds _ hε)).mono fun n hn ↦ by
        simpa only [Function.comp_def,hSame,mem_ball] using hn)
      ((hBL.eventually (ball_mem_nhds _ hε)).mono fun n hn h ↦ by
        simpa only [hElse n h,mem_ball] using hn)
  have hDR : RadialBelow D g := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact eventually_atTop_on_strict_range_and_complement hτ
      ((hRight.eventually (ball_mem_nhds _ hε)).mono fun n hn ↦ by
        simpa only [Function.comp_def,hSame,mem_ball] using hn)
      ((hBR.eventually (ball_mem_nhds _ hε)).mono fun n hn h ↦ by
        simpa only [hElse n h,mem_ball] using hn)
  exact ⟨D,hSame,hNZ,hDL,hDR⟩

/-- A strictly refined empty-gap probe cannot gain comparability with
any already represented scale. The proof uses the old comparison only
after extending the actual refined probe exactly on its native range. -/
theorem native_radial_gap_exclusion_refine
    {J : Type*} (r : J → ℕ → ℝ) {f g : ℕ → ℝ}
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n) (hGap : RadialBelow f g)
    (hEmpty : ∀ D : ℕ → ℝ, (∀ᶠ n in atTop, D n ≠ 0) →
      RadialBelow f D → RadialBelow D g →
      ∀ j, RadialBelow (r j) D ∨ RadialBelow D (r j))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, d n ≠ 0)
    (hLeft : RadialBelow (f ∘ τ) d) (hRight : RadialBelow d (g ∘ τ)) :
    ∀ j, RadialBelow (r j ∘ τ) d ∨ RadialBelow d (r j ∘ τ) := by
  obtain ⟨D,hD,hNZ,hL,hR⟩ := exists_radial_gap_scale_extension hf hg hGap hτ hd hLeft hRight
  intro j
  rcases hEmpty D hNZ hL hR j with hj | hj
  · exact Or.inl ((hj.comp hτ.tendsto_atTop).congr fun n ↦ by simp only [Function.comp_def,hD])
  · exact Or.inr ((hj.comp hτ.tendsto_atTop).congr fun n ↦ by simp only [Function.comp_def,hD])

/-- Empty-gap exclusion also survives replacing the displayed radial
representative widths by the actual physical endpoint scales in the
same positive comparable classes. -/
theorem native_radial_gap_exclusion_of_actual_comparable_widths
    {J : Type*} (r : J → ℕ → ℝ) {f g f' g' : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, f n ≠ 0) (hg : ∀ᶠ n in atTop, g n ≠ 0)
    (hg' : ∀ᶠ n in atTop, g' n ≠ 0)
    (hF : RadialComparable f f') (hG : RadialComparable g g')
    (hEmpty : ∀ D : ℕ → ℝ, (∀ᶠ n in atTop, D n ≠ 0) →
      RadialBelow f' D → RadialBelow D g' →
      ∀ j, RadialBelow (r j) D ∨ RadialBelow D (r j))
    (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop, d n ≠ 0)
    (hLeft : RadialBelow f d) (hRight : RadialBelow d g) :
    ∀ j, RadialBelow (r j) d ∨ RadialBelow d (r j) :=
  hEmpty d hd
    (radialComparable_below_trans hf hd (radialComparable_symm hF) hLeft)
    (radialBelow_comparable_trans hg hg' hRight hG)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.eventually_atTop_on_strict_range_and_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.eventually_atTop_on_strict_range_and_complement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_radial_gap_scale_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_radial_gap_scale_extension

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_radial_gap_exclusion_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_radial_gap_exclusion_refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_radial_gap_exclusion_of_actual_comparable_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_radial_gap_exclusion_of_actual_comparable_widths
