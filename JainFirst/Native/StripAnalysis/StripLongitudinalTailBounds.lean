module

public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
public import JainFirst.Native.StripAnalysis.TwoEndDecay
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-!
# Bounds for the genuine longitudinal velocity at two chord ends

The chord depends only on strip time. Its contribution to the
longitudinal derivative and the first jet of that derivative vanishes.
The absolute first spatial derivative is bounded through both ends.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

/-- Genuine ambient chord jets bound the spatial derivative and give the
same exponential rate for the longitudinal velocity and its derivative. -/
theorem exists_strip_longitudinal_bounds_of_chordJets (f : Point → F)
    (hf : ContDiffOn ℝ ∞ f closedStrip) (g : Bool → ℝ → F)
    (hg : ∀ out, ContDiffOn ℝ ∞ (g out) Width) {rate : ℝ} (hrate : 0 ≤ rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖iteratedFDerivWithin ℝ k (fun w : Point ↦ f w - g out w.2) closedStrip z‖ ≤
        C * Real.exp (-(rate * |z.1|))) :
    ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ f closedStrip z‖ ≤ A ∧
      ‖stripLongitudinal f z‖ + ‖fderivWithin ℝ (stripLongitudinal f) closedStrip z‖ ≤
        B * Real.exp (-(rate * |z.1|)) := by
  let w := stripLongitudinal f
  let d := fderivWithin ℝ f closedStrip
  let W (z : Point) := ‖w z‖ + ‖fderivWithin ℝ w closedStrip z‖
  have hd : ContDiffOn ℝ ∞ d closedStrip := hf.fderivWithin uniqueDiffOn_closedStrip (by simp)
  have hw : ContDiffOn ℝ ∞ w closedStrip := hd.clm_apply (contDiffOn_const (c := ((1, 0) : Point)))
  have hW : ContinuousOn W closedStrip := hw.continuousOn.norm.add
    (hw.fderivWithin (m := 0) uniqueDiffOn_closedStrip (by simp)).continuousOn.norm
  have hW_nonneg (z : Point) : 0 ≤ W z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLocal (out : Bool) : ∃ A B R : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖d z‖ ≤ A ∧ W z ≤ B * Real.exp (-(rate * |z.1|)) := by
    let c : Point → F := fun z ↦ g out z.2
    let e := f - c
    have hc : ContDiffOn ℝ ∞ c closedStrip := (hg out).comp contDiffOn_snd (fun _ hz ↦ hz)
    have he : ContDiffOn ℝ ∞ e closedStrip := hf.sub hc
    have hEq : EqOn (stripLongitudinal e) w closedStrip :=
      stripLongitudinal_sub_snd_eq f (g out) (hf.differentiableOn (by simp)) ((hg out).differentiableOn (by simp))
    have hgc : ContinuousOn (fderivWithin ℝ (g out) Width) Width :=
      ((hg out).fderivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    let M₀ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    have hcBound (z : Point) (hz : z ∈ closedStrip) : ‖fderivWithin ℝ c closedStrip z‖ ≤ M₀ := by
      have hS : MapsTo (Prod.snd : Point → ℝ) closedStrip Width := fun _ h ↦ h
      have hgD := ((hg out).differentiableOn (by simp) z.2 hz).hasFDerivWithinAt
      have hsD : HasFDerivWithinAt (Prod.snd : Point → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
          closedStrip z := hasFDerivAt_snd.hasFDerivWithinAt
      have hD := (hgD.comp z hsD hS).fderivWithin (uniqueDiffOn_closedStrip z hz)
      rw [show fderivWithin ℝ c closedStrip z = _ from hD]
      calc
        _ ≤ ‖fderivWithin ℝ (g out) Width z.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M₀ * 1 := mul_le_mul ((hM z.2 hz).trans (le_max_left _ _))
          (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) hM₀
        _ = M₀ := mul_one _
    obtain ⟨C₁, R₁, hC₁, hR₁, h₁⟩ := hEnd out 1
    obtain ⟨C₂, R₂, hC₂, _, h₂⟩ := hEnd out 2
    let R := max R₁ R₂
    refine ⟨C₁ + M₀, C₁ + C₂, R, add_nonneg hC₁ hM₀, add_nonneg hC₁ hC₂,
      hR₁.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
    have hs₁ : if out then z.1 ≤ -R₁ else R₁ ≤ z.1 := by
      cases out
      · exact (le_max_left _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_left _ _))
    have hs₂ : if out then z.1 ≤ -R₂ else R₂ ≤ z.1 := by
      cases out
      · exact (le_max_right _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_right _ _))
    have hb₁ : ‖iteratedFDerivWithin ℝ 1 e closedStrip z‖ ≤ C₁ * Real.exp (-(rate * |z.1|)) := h₁ z hz hs₁
    have hb₂ : ‖iteratedFDerivWithin ℝ 2 e closedStrip z‖ ≤ C₂ * Real.exp (-(rate * |z.1|)) := h₂ z hz hs₂
    have hw₁ : ‖w z‖ ≤ C₁ * Real.exp (-(rate * |z.1|)) := by
      rw [← hEq hz]
      exact (norm_stripLongitudinal_le_firstJet e hz).trans hb₁
    have hw₂ : ‖fderivWithin ℝ w closedStrip z‖ ≤ C₂ * Real.exp (-(rate * |z.1|)) := by
      rw [fderivWithin_congr' hEq.symm hz]
      exact (norm_fderivWithin_stripLongitudinal_le_secondJet (he.of_le (by simp)) hz).trans hb₂
    refine ⟨?_, (add_le_add hw₁ hw₂).trans_eq (by simp only [add_mul])⟩
    have hdf : fderivWithin ℝ e closedStrip z = d z - fderivWithin ℝ c closedStrip z :=
      (((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).sub
        (hc.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
    rw [norm_iteratedFDerivWithin_one e (uniqueDiffOn_closedStrip z hz)] at hb₁
    have hexp : Real.exp (-(rate * |z.1|)) ≤ 1 := Real.exp_le_one_iff.2
      (neg_nonpos.mpr (mul_nonneg hrate (abs_nonneg _)))
    calc
      ‖d z‖ = ‖fderivWithin ℝ e closedStrip z + fderivWithin ℝ c closedStrip z‖ := by
        rw [hdf, sub_add_cancel]
      _ ≤ ‖fderivWithin ℝ e closedStrip z‖ + ‖fderivWithin ℝ c closedStrip z‖ := norm_add_le _ _
      _ ≤ C₁ + M₀ := add_le_add (hb₁.trans (mul_le_of_le_one_right hC₁ hexp)) (hcBound z hz)
  obtain ⟨A₀, B₀, R₀, _, _, _, hL⟩ := hLocal true
  obtain ⟨A₁, B₁, R₁, _, _, _, hR⟩ := hLocal false
  let R := max R₀ R₁
  have hLeft (z : Point) (hz : z ∈ closedStrip) (hs : z.1 < -R) :=
    hL z hz (hs.le.trans (neg_le_neg (le_max_left _ _)))
  have hRight (z : Point) (hz : z ∈ closedStrip) (hs : R < z.1) :=
    hR z hz ((le_max_right _ _).trans hs.le)
  obtain ⟨A, hA, hBound⟩ := exists_global_strip_expDecay_of_tailBounds d hd.continuousOn
    (κ := 0) (R := R) (C₀ := A₀) (C₁ := A₁) (by norm_num)
    (fun z hz hl ↦ by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using (hLeft z hz hl).1)
    (fun z hz hr ↦ by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using (hRight z hz hr).1)
  obtain ⟨B, hB, hDecay⟩ := exists_global_strip_expDecay_of_tailBounds W hW hrate
    (R := R) (C₀ := B₀) (C₁ := B₁)
    (fun z hz hl ↦ by
      rw [Real.norm_of_nonneg (hW_nonneg z), neg_mul]
      exact (hLeft z hz hl).2)
    (fun z hz hr ↦ by
      rw [Real.norm_of_nonneg (hW_nonneg z), neg_mul]
      exact (hRight z hz hr).2)
  refine ⟨A, hA, B, hB, fun z hz ↦ ⟨?_, ?_⟩⟩
  · simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hBound z hz
  · have hb := hDecay z hz
    rw [Real.norm_of_nonneg (hW_nonneg z), neg_mul] at hb
    exact hb

end JainFirst.Native.StripAnalysis

