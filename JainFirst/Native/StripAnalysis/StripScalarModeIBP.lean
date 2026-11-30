module

public import JainFirst.Native.StripAnalysis.StripRealBoundaryModes
public import JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.StripAnalysis.StripModeSlice
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Integration by parts against one real transverse mode on the native core. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5850000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Ioo (0 : ℝ) 1
local notation "ν" => (volume.restrict Width : Measure ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

theorem scalarStripMode_neg_eq_multiplier (k : ℤ) (t : ℝ) :
    scalarStripMode (-k) t = Complex.exp (((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I) := by
  simp only [scalarStripMode, scalarStripModeRate, Int.cast_neg, mul_neg, neg_mul, neg_neg]

private theorem hasDerivAt_scalarStripMode_neg (k : ℤ) (t : ℝ) :
    HasDerivAt (scalarStripMode (-k))
      (scalarStripMode (-k) t * ((scalarStripModeRate k : ℂ) * I)) t := by
  have h := hasDerivAt_scalarStripMode (-k) t
  simpa only [scalarStripModeRate, Int.cast_neg, mul_neg, neg_neg] using h

private theorem continuous_modeProbe (k : ℤ) {u : Point → ℂ} (hu : Continuous u) :
    Continuous (scalarStripModeProbe k u) :=
  Complex.continuous_re.comp ((continuous_modeProbeMultiplier k).mul hu)

private theorem hasCompactSupport_modeProbe (k : ℤ) {u : Point → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (scalarStripModeProbe k u) :=
  (hu.mul_left (f := fun z : Point ↦ Complex.exp (((Real.pi * (k : ℝ) * z.2 : ℝ) : ℂ) * I))).comp_left
    (g := Complex.re) (by simp)

private theorem hasDerivAt_along_s {u : Point → ℂ} {s t : ℝ}
    (hu : DifferentiableAt ℝ u (s, t)) :
    HasDerivAt (fun r : ℝ ↦ u (r, t)) (fderiv ℝ u (s, t) (1, 0)) s :=
  hu.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

private theorem hasDerivAt_along_t {u : Point → ℂ} {s t : ℝ}
    (hu : DifferentiableAt ℝ u (s, t)) :
    HasDerivAt (fun r : ℝ ↦ u (s, r)) (fderiv ℝ u (s, t) (0, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- On the actual compactly supported smooth core the real mode pairing
moves the longitudinal derivative to the compact test. The transverse
boundary term vanishes because both traces are real. -/
theorem integral_scalarStripMode_core_ibp (k : ℤ) (u : Point → ℂ)
    (hu : ContDiff ℝ 2 u) (huC : HasCompactSupport u)
    (hTrace : ∀ s, u (s, 0) ∈ scalarStripRealLine ∧ u (s, 1) ∈ scalarStripRealLine)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    ∫ z, φ z.1 * scalarStripModeProbe k (fun w ↦ fderiv ℝ u w (1, 0) + I * fderiv ℝ u w (0, 1)) z +
      (deriv φ z.1 - scalarStripModeRate k * φ z.1) * scalarStripModeProbe k u z ∂μStrip = 0 := by
  let us (z : Point) := fderiv ℝ u z (1, 0)
  let ut (z : Point) := fderiv ℝ u z (0, 1)
  let A := scalarStripModeProbe k u
  let B := scalarStripModeProbe k us
  let C := scalarStripModeProbe k (fun z ↦ I * ut z)
  let freq := scalarStripModeRate k
  let e := scalarStripMode (-k)
  let S (z : Point) := deriv φ z.1 * A z + φ z.1 * B z
  let T (z : Point) := φ z.1 * (C z - freq * A z)
  have he (z : Point) (f : Point → ℂ) : scalarStripModeProbe k f z = (e z.2 * f z).re := by
    change scalarStripModeProbe k f z = (scalarStripMode (-k) z.2 * f z).re
    rw [scalarStripModeProbe, scalarStripMode_neg_eq_multiplier]
  have hdc := hu.continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hAc : Continuous A := continuous_modeProbe k hu.continuous
  have hBc : Continuous B := continuous_modeProbe k (hdc.clm_apply continuous_const)
  have hCc : Continuous C := continuous_modeProbe k
    (continuous_const.mul (hdc.clm_apply continuous_const))
  have hAK : HasCompactSupport A := hasCompactSupport_modeProbe k huC
  have hBK : HasCompactSupport B := hasCompactSupport_modeProbe k (huC.fderiv_apply ℝ (1, 0))
  have hCK : HasCompactSupport C := hasCompactSupport_modeProbe k
    ((huC.fderiv_apply ℝ (0, 1)).mul_left (f := fun _ ↦ I))
  have hφ' := hφ.continuous_deriv (by simp)
  have hSc : Continuous S := ((hφ'.comp continuous_fst).mul hAc).add
    ((hφ.continuous.comp continuous_fst).mul hBc)
  have hTc : Continuous T := (hφ.continuous.comp continuous_fst).mul
    (hCc.sub (continuous_const.mul hAc))
  have hSK : HasCompactSupport S := hAK.mul_left.add hBK.mul_left
  have hTK : HasCompactSupport T := (hCK.sub hAK.mul_left).mul_left
  have hSi : Integrable S μStrip := (hSc.integrable_of_hasCompactSupport hSK).integrableOn
  have hTi : Integrable T μStrip := (hTc.integrable_of_hasCompactSupport hTK).integrableOn
  have hS0 : ∫ z, S z ∂μStrip = 0 := by
    rw [scalarStripMeasure_eq_prod] at hSi ⊢
    rw [integral_prod_symm _ hSi]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun t ↦ ?_
    let f (s : ℝ) := φ s * (e t * u (s, t)).re
    have hfs : HasCompactSupport f := hφC.mul_right
    have hD (s : ℝ) : HasDerivAt f (S (s, t)) s := by
      have h := (hasDerivAt_along_s (hu.differentiable (by norm_num) (s, t))).const_mul (e t)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
      have hD := ((hφ.differentiable (by simp) s).hasDerivAt).mul hre
      convert hD using 1
      · rfl
      · simp only [S, A, B, he, us, Function.comp_apply, Complex.reCLM_apply]
    have hInt : Integrable (fun s ↦ S (s, t)) := by
      apply (hSc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      exact hφC.deriv.mul_right.add hφC.mul_right
    exact (integral_of_hasDerivAt_of_tendsto hD hInt
      (hfs.is_zero_at_infty.mono_left atBot_le_cocompact)
      (hfs.is_zero_at_infty.mono_left atTop_le_cocompact)).trans (sub_self _)
  have hT0 : ∫ z, T z ∂μStrip = 0 := by
    rw [scalarStripMeasure_eq_prod] at hTi ⊢
    rw [integral_prod _ hTi]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun s ↦ ?_
    let f (t : ℝ) := -φ s * (e t * u (s, t)).im
    have hD (t : ℝ) : HasDerivAt f (T (s, t)) t := by
      have h := ((hasDerivAt_scalarStripMode_neg k t).mul
        (hasDerivAt_along_t (hu.differentiable (by norm_num) (s, t))))
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
      have hh := him.const_mul (-φ s)
      convert hh using 1
      · rfl
      · dsimp only [T, C, A, ut, freq]
        rw [he, he]
        simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
    have hct : Continuous (fun t ↦ T (s, t)) := hTc.comp (continuous_const.prodMk continuous_id)
    have hDInt := hct.intervalIntegrable (μ := volume) 0 1
    have h0 : f 0 = 0 := by
      have h := mem_scalarStripRealLine.mp (hTrace s).1
      simp [f, e, scalarStripMode_zero, h]
    have h1 : f 1 = 0 := by
      have h := mem_scalarStripRealLine.mp (hTrace s).2
      simp only [f, e, scalarStripMode_one, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, h, mul_zero, zero_mul, add_zero]
    change (∫ t, T (s, t) ∂ν) = 0
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t) hDInt, h0, h1, sub_zero]
  have hEq (z : Point) :
      φ z.1 * scalarStripModeProbe k (fun w ↦ fderiv ℝ u w (1, 0) + I * fderiv ℝ u w (0, 1)) z +
      (deriv φ z.1 - freq * φ z.1) * scalarStripModeProbe k u z = S z + T z := by
    simp only [S, T, A, B, C, us, ut, he, mul_add, Complex.add_re]
    ring
  calc
    _ = ∫ z, S z + T z ∂μStrip := integral_congr_ae (ae_of_all _ hEq)
    _ = 0 := by rw [integral_add hSi hTi, hS0, hT0, add_zero]

end JainFirst.Native.StripAnalysis

