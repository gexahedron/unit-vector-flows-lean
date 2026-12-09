module

public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2TraceBound

/-! Cancellation of common strip-end profiles in the actual derivatives. -/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Point" => (ℝ × ℝ)

/-- Two smooth fields with the same end profiles have a genuinely decaying
difference. The estimate uses the original derivatives on the closed strip. -/
theorem exists_stripDifference_jet_decay
    (f g : Point → F) (ends : Bool → Point → F)
    (hf : ContDiffOn ℝ ∞ f closedStrip) (hg : ContDiffOn ℝ ∞ g closedStrip)
    (hends : ∀ out, ContDiffOn ℝ ∞ (ends out) closedStrip) (rate : ℝ)
    (hfEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (f - ends out) closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|))
    (hgEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (g - ends out) closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|)) :
    ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, R ≤ |z.1| →
        ‖iteratedFDerivWithin ℝ k (f - g) closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
  intro k
  have hLocal (out : Bool) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (f - g) closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
    obtain ⟨Cf, Rf, hCf, hRf, hfB⟩ := hfEnd out k
    obtain ⟨Cg, Rg, hCg, _, hgB⟩ := hgEnd out k
    refine ⟨Cf + Cg, max Rf Rg, add_nonneg hCf hCg,
      hRf.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
    have hsf : if out then z.1 ≤ -Rf else Rf ≤ z.1 := by
      cases out
      · exact (le_max_left _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_left _ _))
    have hsg : if out then z.1 ≤ -Rg else Rg ≤ z.1 := by
      cases out
      · exact (le_max_right _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_right _ _))
    have heq : f - g = (f - ends out) - (g - ends out) := by
      funext z
      simp only [Pi.sub_apply]
      abel
    rw [heq, iteratedFDerivWithin_sub_apply (i := k) (f := f - ends out) (g := g - ends out)
      (((hf.sub (hends out)).of_le (by simp)) z hz)
      (((hg.sub (hends out)).of_le (by simp)) z hz) uniqueDiffOn_closedStrip hz]
    exact ((norm_sub_le _ _).trans (add_le_add (hfB z hz hsf) (hgB z hz hsg))).trans_eq
      (by ring)
  obtain ⟨C₀, R₀, hC₀, hR₀, hL⟩ := hLocal true
  obtain ⟨C₁, R₁, _, _, hR⟩ := hLocal false
  refine ⟨max C₀ C₁, max R₀ R₁, hC₀.trans (le_max_left _ _),
    hR₀.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
  rcases lt_or_ge z.1 0 with hneg | hpos
  · have h : z.1 ≤ -R₀ := by
      rw [abs_of_neg hneg] at hs
      linarith [le_max_left R₀ R₁]
    exact (hL z hz h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have h : R₁ ≤ z.1 := (le_max_right _ _).trans (by rwa [abs_of_nonneg hpos] at hs)
    exact (hR z hz h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- The all-order tail estimates in particular control the value and the
full first derivative together, as required by inverse coordinate formulas. -/
theorem exists_strip_firstJet_decay_of_jets
    (e : Point → F) (rate : ℝ)
    (hEnd : ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ closedStrip, R ≤ |z.1| →
        ‖iteratedFDerivWithin ℝ k e closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|)) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, h₀⟩ := hEnd 0
  obtain ⟨C₁, R₁, hC₁, _, h₁⟩ := hEnd 1
  refine ⟨C₀ + C₁, max R₀ R₁, add_nonneg hC₀ hC₁,
    hR₀.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
  have hb₀ := h₀ z hz ((le_max_left _ _).trans hs)
  have hb₁ := h₁ z hz ((le_max_right _ _).trans hs)
  rw [norm_iteratedFDerivWithin_zero] at hb₀
  rw [norm_iteratedFDerivWithin_one e (uniqueDiffOn_closedStrip z hz)] at hb₁
  exact (add_le_add hb₀ hb₁).trans_eq (by ring)

end JainFirst.Native.StripAnalysis
