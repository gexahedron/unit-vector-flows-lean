module

public import JainFirst.Native.StripAnalysis.StripThreePieceCutoffs
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.StripGluingSplice

/-! Literal plateau/crossed cutoff readbacks from the existing physical phase estimates,
isolated to the generic strip cutoffs and smooth weight, and the quantitative
smooth-weight error used by the two translated physical probes. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow

open JainFirst.Native.StripAnalysis JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- On the fixed left observation window shifted to its actual far
left plateau, the left source guard is one and the right guard is zero. -/
theorem sourceCutoffs_left_window {ℓ R s : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hs : |s + ℓ| ≤ R) :
    threeStripSourceWeight ℓ 0 s = 1 ∧ threeStripSourceWeight ℓ 2 s = 0 := by
  have hs₁ : s ≤ -ℓ / 2 := by linarith only [le_abs_self (s + ℓ), hs, hR]
  refine ⟨?_, ?_⟩
  · change TauCeti.Floer.pregluingCutoff ((s + ℓ / 8) / (ℓ / 32)) = 1
    apply TauCeti.Floer.pregluingCutoff_of_le_neg_one
    apply (div_le_iff₀ (by positivity : 0 < ℓ / 32)).2
    rw [neg_one_mul]
    linarith
  · apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := (threeStripSourceWeight_tsupport hℓ).2.2 ht
    change 3 * ℓ / 32 ≤ s at hh
    linarith

/-- The symmetric statement on the actual right plateau. -/
theorem sourceCutoffs_right_window {ℓ R s : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hs : |s - ℓ| ≤ R) :
    threeStripSourceWeight ℓ 2 s = 1 ∧ threeStripSourceWeight ℓ 0 s = 0 := by
  have hs₁ : ℓ / 2 ≤ s := by linarith only [neg_le_abs (s - ℓ), hs, hR]
  refine ⟨?_, ?_⟩
  · change TauCeti.Floer.pregluingCutoff ((-s + ℓ / 8) / (ℓ / 32)) = 1
    apply TauCeti.Floer.pregluingCutoff_of_le_neg_one
    apply (div_le_iff₀ (by positivity : 0 < ℓ / 32)).2
    rw [neg_one_mul]
    linarith
  · apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := (threeStripSourceWeight_tsupport hℓ).1 ht
    change s ≤ -3 * ℓ / 32 at hh
    linarith

/-- The smooth gauge used by the actual splice contributes a scalar
whose error from one decays at least as the inverse distance along
the end. No rate of convergence of the gluing family is used here. -/
theorem abs_smoothPhaseWeight_sub_one_le (δ : ℝ) (hδ : 0 ≤ δ) {s : ℝ} (hs : s ≠ 0) :
    |Real.exp (-δ * (Real.sqrt (s ^ 2 + 1) - |s|)) - 1| ≤ δ / (2 * |s|) := by
  let v := Real.sqrt (s ^ 2 + 1)
  have hvsq : v ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hu : 0 < |s| := abs_pos.mpr hs
  have hv : |s| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod : (v - |s|) * (v + |s|) = 1 := by
    nlinarith only [hvsq, sq_abs s]
  have hgap : v - |s| ≤ 1 / (2 * |s|) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * |s|)).2
    calc
      (v - |s|) * (2 * |s|) ≤ (v - |s|) * (v + |s|) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hv)
      _ = 1 := hprod
  have hneg : -δ * (v - |s|) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sub_nonneg.mpr hv)
  have hExp₀ : Real.exp (-δ * (v - |s|)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  have hExp₁ := Real.add_one_le_exp (-δ * (v - |s|))
  change |Real.exp (-δ * (v - |s|)) - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hExp₀)]
  calc
    _ ≤ δ * (v - |s|) := by linarith only [hExp₁]
    _ ≤ δ * (1 / (2 * |s|)) := mul_le_mul_of_nonneg_left hgap hδ
    _ = _ := by ring

/-- Exact left diagonal exponent on the shifted fixed compact support;
the phase response error is uniformly O(1/ℓ). -/
theorem left_diagonal_phase_factor_bound (δ : ℝ) (hδ : 0 ≤ δ)
    {ℓ R w : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ) (hw : |w| ≤ R) :
    |Real.exp (δ * ℓ - δ * Real.sqrt ((w - ℓ) ^ 2 + 1) + -δ * w) - 1| ≤ δ / ℓ := by
  have hs : w - ℓ ≤ -ℓ / 2 := by linarith only [le_abs_self w, hw, hR]
  have hneg : w - ℓ < 0 := by linarith
  rw [show δ * ℓ - δ * Real.sqrt ((w - ℓ) ^ 2 + 1) + -δ * w =
      -δ * (Real.sqrt ((w - ℓ) ^ 2 + 1) - |w - ℓ|) by
        rw [abs_of_neg hneg]
        ring]
  exact (abs_smoothPhaseWeight_sub_one_le δ hδ hneg.ne).trans
    (div_le_div_of_nonneg_left hδ hℓ (by rw [abs_of_neg hneg]; linarith))

/-- Exact right diagonal exponent, with the opposite directional gauge. -/
theorem right_diagonal_phase_factor_bound (δ : ℝ) (hδ : 0 ≤ δ)
    {ℓ R w : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ) (hw : |w| ≤ R) :
    |Real.exp (δ * ℓ - δ * Real.sqrt ((w + ℓ) ^ 2 + 1) + δ * w) - 1| ≤ δ / ℓ := by
  have hs : ℓ / 2 ≤ w + ℓ := by linarith only [neg_le_abs w, hw, hR]
  have hpos : 0 < w + ℓ := by linarith
  rw [show δ * ℓ - δ * Real.sqrt ((w + ℓ) ^ 2 + 1) + δ * w =
      -δ * (Real.sqrt ((w + ℓ) ^ 2 + 1) - |w + ℓ|) by
        rw [abs_of_pos hpos]
        ring]
  exact (abs_smoothPhaseWeight_sub_one_le δ hδ hpos.ne').trans
    (div_le_div_of_nonneg_left hδ hℓ (by rw [abs_of_pos hpos]; linarith))

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.sourceCutoffs_left_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.sourceCutoffs_left_window

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.sourceCutoffs_right_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.sourceCutoffs_right_window

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.abs_smoothPhaseWeight_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.abs_smoothPhaseWeight_sub_one_le

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.left_diagonal_phase_factor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.left_diagonal_phase_factor_bound

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.right_diagonal_phase_factor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseWindow.right_diagonal_phase_factor_bound
