module

public import JainFirst.Native.StripAnalysis.StripScalarCrossingRange
import all JainFirst.Native.StripAnalysis.StripScalarCrossingRange

/-! Dual modal equations of the completed scalar strip operator. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ pDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (pDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

/-- Smooth longitudinal tests in one transverse mode are actual native weighted
states and give the displayed scalar trajectory forcing. -/
theorem exists_scalarStripMode_test (c : ℝ →ᵇ ℝ) (δ : ℝ) (k : ℤ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    ∃ x : StripW1p δ scalarStripRealPlanes 4,
      (scalarStripOperator c δ 4 x : Point → ℂ) =ᵐ[μStrip] fun z ↦
        Real.exp (δ * |z.1|) • scalarStripModeField k
          (fun s ↦ deriv φ s + (scalarStripModeRate k + c s) * φ s) z := by
  let f (s : ℝ) := ‖φ s‖ + ‖deriv φ s‖
  have hfC : HasCompactSupport f := hφC.norm.add hφC.deriv.norm
  obtain ⟨R, hR⟩ := hfC.isBounded.subset_closedBall (0 : ℝ)
  have hφTail (s : ℝ) (hs : R + 1 ≤ |s|) :
      ‖φ s‖ + ‖deriv φ s‖ ≤ (0 : ℝ) * Real.exp (-((δ + 1) * |s|)) := by
    rw [zero_mul]
    change f s ≤ 0
    apply le_of_eq
    apply image_eq_zero_of_notMem_tsupport (f := f)
    intro h
    have hr := hR h
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hr
    linarith
  obtain ⟨x, _, hx⟩ := exists_scalarStripMode_of_exp_decay (lt_add_one δ) (by rfl : (0 : ℝ) ≤ 0)
    k φ hφ hφTail 4 (by norm_num)
  exact ⟨x, hx c⟩

/-- An actual conjugate-exponent annihilator satisfies the reversed scalar
trajectory equation in each transverse mode, with the genuine target weight. -/
theorem scalarStripAnnihilator_mode_weak (c : ℝ →ᵇ ℝ) (δ : ℝ) (η : Lp ℂ pDual μStrip)
    (hAnn : ∀ x : StripW1p δ scalarStripRealPlanes 4,
      (∫ z, ⟪η z, scalarStripOperator c δ 4 x z⟫ ∂μStrip) = 0)
    (k : ℤ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ s, (deriv φ s + (scalarStripModeRate k + c s) * φ s) *
      (Real.exp (δ * |s|) * scalarStripModeSlice k η s)) = 0 := by
  let b (s : ℝ) := deriv φ s + (scalarStripModeRate k + c s) * φ s
  let f (s : ℝ) := b s * Real.exp (δ * |s|)
  have hb : Continuous b := (hφ.continuous_deriv (by simp)).add
    ((continuous_const.add c.continuous).mul hφ.continuous)
  have hbC : HasCompactSupport b := hφC.deriv.add hφC.mul_left
  have hf : Continuous f := hb.mul (continuous_const.mul continuous_abs).rexp
  have hfC : HasCompactSupport f := hbC.mul_right
  obtain ⟨x, hx⟩ := exists_scalarStripMode_test c δ k φ hφ hφC
  calc
    _ = ∫ s, f s * scalarStripModeSlice k η s := by
      apply integral_congr_ae
      exact ae_of_all _ fun s ↦ by dsimp only [f, b]; ring
    _ = ∫ z, f z.1 * scalarStripModeProbe k η z ∂μStrip :=
      (integral_mul_scalarStripModeSlice (p := pDual) (q := 4) (Lp.memLp η) k f hf hfC).symm
    _ = ∫ z, ⟪η z, scalarStripOperator c δ 4 x z⟫ ∂μStrip := by
      apply integral_congr_ae
      filter_upwards [hx] with z hz
      rw [hz, real_inner_smul_right, real_inner_scalarStripModeField_eq k b (η : Point → ℂ) z]
      dsimp only [f]
      ring
    _ = 0 := hAnn x

end JainFirst.Native.StripAnalysis

