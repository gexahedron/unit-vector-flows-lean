module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate

/-! Physical exclusion of already represented footprints on adjacent clean end bands.
This is only radial geometry; no old area is bounded or discarded. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A genuine single occupied annular scale has two uncontaminated
connecting bands. Every old physical footprint is eventually either
inside a fixed multiple of the innermost scale, outside a fixed
positive multiple of the outer scale, or in a fixed positive radial
annulus of the same intermediate scale. The conclusion is inclusion
in the literal complement, not an estimate for already-paid energy.

If there are old charts at several distinct intermediate scales this
criterion must instead be applied at successive adjacent scales. -/
theorem interior_neck_clean_bands_of_old_radial_envelopes
    {ι : Type*} [Fintype ι] (old : ι → ℕ → Set ℂ) (c : ℕ → ℂ)
    (ε d ρ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hεd : ∀ᶠ n in atTop, ε n ≤ d n) (hdρ : ∀ᶠ n in atTop, d n ≤ ρ n)
    {α l u γ : ℝ} (hl : 0 < l) (hγ : 0 < γ)
    (hOld : ∀ j, ∀ᶠ n in atTop, ∀ z ∈ old j n,
      ‖z-c n‖ ≤ α*ε n ∨ (l*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ u*d n) ∨ γ*ρ n ≤ ‖z-c n‖) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧
      (∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
        interiorNeckAnnulus (c n) (ε n*a/2) (2*(d n*b)) ⊆ (⋃ j, old j n)ᶜ) ∧
      (∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
        interiorNeckAnnulus (c n) (d n*a/2) (2*(ρ n*b)) ⊆ (⋃ j, old j n)ᶜ) := by
  let a₀ := 2*(max 0 (max α u))+1
  let b₀ := (min l γ)/2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith [le_max_left 0 (max α u)]
  have hb₀ : 0 < b₀ := half_pos (lt_min hl hγ)
  have hCalibrate (a b : ℝ) (ha : a₀ ≤ a) (hb : b ∈ Ioo 0 b₀) :
      α < a/2 ∧ u < a/2 ∧ 2*b < l ∧ 2*b < γ := by
    have hα := (le_max_left α u).trans (le_max_right 0 (max α u))
    have hu := (le_max_right α u).trans (le_max_right 0 (max α u))
    have hbl := min_le_left l γ
    have hbg := min_le_right l γ
    dsimp [a₀] at ha
    have hb₂ := hb.2
    dsimp [b₀] at hb₂
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hAll := eventually_all.2 hOld
  refine ⟨a₀,b₀,ha₀,hb₀,?_,?_⟩
  · intro a ha b hb
    obtain ⟨hα,_,hbl,hbg⟩ := hCalibrate a b ha hb
    filter_upwards [hdρ,hAll] with n hdn hn
    intro z hz hOldZ
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hOldZ
    rcases hn j z hj with hi | ⟨hm,_⟩ | ho
    · have hi' := mul_lt_mul_of_pos_right hα (hε n)
      have hz' := hz.1
      linarith
    · have hm' := mul_lt_mul_of_pos_right hbl (hd n)
      have hz' := hz.2
      linarith
    · have ho' := mul_lt_mul_of_pos_right hbg (hρ n)
      have hb' := mul_le_mul_of_nonneg_right hdn hb.1.le
      have hz' := hz.2
      linarith
  · intro a ha b hb
    obtain ⟨hα,hu,_,hbg⟩ := hCalibrate a b ha hb
    have ha' := ha₀.trans_le ha
    filter_upwards [hεd,hAll] with n hdn hn
    intro z hz hOldZ
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hOldZ
    rcases hn j z hj with hi | ⟨_,hm⟩ | ho
    · have hi' := mul_lt_mul_of_pos_right hα (hε n)
      have ha'' := mul_le_mul_of_nonneg_right hdn (half_pos ha').le
      have hz' := hz.1
      linarith
    · have hm' := mul_lt_mul_of_pos_right hu (hd n)
      have hz' := hz.1
      linarith
    · have ho' := mul_lt_mul_of_pos_right hbg (hρ n)
      have hz' := hz.2
      linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_clean_bands_of_old_radial_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_clean_bands_of_old_radial_envelopes
