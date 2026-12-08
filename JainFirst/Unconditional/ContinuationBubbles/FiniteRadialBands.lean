module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLens

/-! One common strict subsequence compares every finite actual radial
scale: the two ends and the distances of the old siblings to the
inner centre. Comparable positive distances form bands; smaller and
larger distances are separated in the exact asymptotic sense. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

/-- Strictly smaller radial scale, retaining the actual original ratio. -/
def RadialBelow (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ f n/g n) atTop (𝓝 0)

/-- Same occupied radial band: exact finite nonzero limiting ratio. -/
def RadialComparable (f g : ℕ → ℝ) : Prop :=
  ∃ a > 0, Tendsto (fun n ↦ f n/g n) atTop (𝓝 a)

/-- The common trichotomy for positive radial distances. -/
def RadialTrichotomy (f g : ℕ → ℝ) : Prop :=
  RadialBelow f g ∨ RadialComparable f g ∨ RadialBelow g f

theorem RadialTrichotomy.refine {f g : ℕ → ℝ} (h : RadialTrichotomy f g)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) : RadialTrichotomy (f ∘ τ) (g ∘ τ) := by
  rcases h with h | ⟨a,ha,h⟩ | h
  · exact .inl (h.comp hτ.tendsto_atTop)
  · exact .inr (.inl ⟨a,ha,h.comp hτ.tendsto_atTop⟩)
  · exact .inr (.inr (h.comp hτ.tendsto_atTop))

/-- The two scale ends and finitely many actual sibling distances are
compared on one single strict refinement. No independent subselect
is used later for two different siblings. -/
theorem exists_common_finite_radial_subsequence {J : Type*} [Fintype J]
    (r : J → ℕ → ℝ) (hr : ∀ j, ∀ᶠ n in atTop, 0 < r j n) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ i j, RadialTrichotomy (r i ∘ τ) (r j ∘ τ) := by
  classical
  let P (ij : J × J) (ρ : ℕ → ℕ) := RadialTrichotomy (r ij.1 ∘ ρ) (r ij.2 ∘ ρ)
  have hStep (ij : J × J) (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
      ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧ P ij (ρ ∘ ρ') := by
    let f (n : ℕ) := max 0 (r ij.1 (ρ n)/r ij.2 (ρ n))
    have hEq : (fun n ↦ r ij.1 (ρ n)/r ij.2 (ρ n)) =ᶠ[atTop] f := by
      filter_upwards [hρ.tendsto_atTop.eventually (hr ij.1),hρ.tendsto_atTop.eventually (hr ij.2)]
        with n hi hj
      exact (max_eq_right (div_nonneg hi.le hj.le)).symm
    obtain ⟨τ,hτ,hAlt⟩ := StableExtraction.exists_subseq_finite_or_infinite
      (a := f) (fun n ↦ le_max_left _ _)
    refine ⟨τ,hτ,?_⟩
    have hE : (fun n ↦ r ij.1 (ρ (τ n))/r ij.2 (ρ (τ n))) =ᶠ[atTop] f ∘ τ :=
      hτ.tendsto_atTop.eventually hEq
    rcases hAlt with hF | hInf
    · obtain ⟨a,ha,hLim⟩ := hF
      have hL : Tendsto (fun n ↦ r ij.1 (ρ (τ n))/r ij.2 (ρ (τ n))) atTop (𝓝 a) :=
        hLim.congr' hE.symm
      rcases eq_or_lt_of_le ha with rfl | hpos
      · exact .inl hL
      · exact .inr (.inl ⟨a,hpos,hL⟩)
    · exact .inr (.inr
      ((tendsto_inv_atTop_zero.comp (hInf.congr' hE.symm)).congr fun n ↦ inv_div _ _))
  obtain ⟨τ,hτ,hP⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset (J × J))) (P := P)
    (fun ij _ ρ hρ ↦ hStep ij ρ hρ)
    (fun _ _ _ _ hκ h ↦ h.refine hκ)
  exact ⟨τ,hτ,fun i j ↦ hP (i,j) (Finset.mem_univ _)⟩

theorem radialBelow_trans {f g h : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, g n ≠ 0) (hh : ∀ᶠ n in atTop, h n ≠ 0)
    (hfg : RadialBelow f g) (hgh : RadialBelow g h) : RadialBelow f h := by
  unfold RadialBelow at hfg hgh ⊢
  have hmul := hfg.mul hgh
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [hg,hh] with n h₁ h₂
  field_simp

theorem radialComparable_refl {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, f n ≠ 0) :
    RadialComparable f f :=
  ⟨1,one_pos,tendsto_const_nhds.congr' (hf.mono fun _ hn ↦ (div_self hn).symm)⟩

theorem radialComparable_symm {f g : ℕ → ℝ} (hfg : RadialComparable f g) :
    RadialComparable g f := by
  obtain ⟨a,ha,hA⟩ := hfg
  exact ⟨a⁻¹,inv_pos.2 ha,(hA.inv₀ ha.ne').congr fun n ↦ inv_div _ _⟩

theorem radialComparable_trans {f g h : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, g n ≠ 0) (hh : ∀ᶠ n in atTop, h n ≠ 0)
    (hfg : RadialComparable f g) (hgh : RadialComparable g h) : RadialComparable f h := by
  obtain ⟨a,ha,hA⟩ := hfg
  obtain ⟨b,hb,hB⟩ := hgh
  refine ⟨a*b,mul_pos ha hb,(hA.mul hB).congr' ?_⟩
  filter_upwards [hg,hh] with n h₁ h₂
  field_simp

theorem radialBelow_comparable_trans {f g h : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, g n ≠ 0) (hh : ∀ᶠ n in atTop, h n ≠ 0)
    (hfg : RadialBelow f g) (hgh : RadialComparable g h) : RadialBelow f h := by
  unfold RadialBelow at hfg ⊢
  obtain ⟨b,_,hB⟩ := hgh
  have hmul := hfg.mul hB
  rw [zero_mul] at hmul
  apply hmul.congr'
  filter_upwards [hg,hh] with n h₁ h₂
  field_simp

theorem radialComparable_below_trans {f g h : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, g n ≠ 0) (hh : ∀ᶠ n in atTop, h n ≠ 0)
    (hfg : RadialComparable f g) (hgh : RadialBelow g h) : RadialBelow f h := by
  unfold RadialBelow at hgh ⊢
  obtain ⟨a,_,hA⟩ := hfg
  have hmul := hA.mul hgh
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [hg,hh] with n h₁ h₂
  field_simp

theorem RadialBelow.not_comparable {f g : ℕ → ℝ} (h : RadialBelow f g) :
    ¬ RadialComparable f g := by
  rintro ⟨a,ha,hA⟩
  exact ha.ne' (tendsto_nhds_unique hA h)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_finite_radial_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_finite_radial_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.radialComparable_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.radialComparable_trans
