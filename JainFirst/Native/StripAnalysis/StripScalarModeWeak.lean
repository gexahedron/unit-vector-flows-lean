module

public import JainFirst.Native.StripAnalysis.StripScalarModeIBP
public import JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.Native.BlockF2ClosedCore
import TauCeti.MeasureTheory.Function.Lp.Duality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Weak trajectory equations for the modes of the actual completed strip. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (exists_stripCore_contDiff_two_representative stripOpen_ae stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "Raw" => Lp (ℂ × ℂ × ℂ) 4 ν
local notation "Target" => StripLp (E := ℂ) 4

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

private def modeAt (k : ℤ) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((ContinuousLinearMap.mul ℂ ℂ)
    (Complex.exp (((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I))).restrictScalars ℝ)

private theorem modeProbe_eq (k : ℤ) (f : Point → ℂ) (z : Point) :
    scalarStripModeProbe k f z = modeAt k z.2 (f z) := rfl

private def probeTest (k : ℤ) (f : ℝ → ℝ) (z : Point) : ℂ :=
  (f z.1 : ℂ) * Complex.exp (((Real.pi * (k : ℝ) * z.2 : ℝ) : ℂ) * I)

private theorem memLp_probeTest (k : ℤ) {f : ℝ → ℝ} (hf : Continuous f)
    (hfC : HasCompactSupport f) : MemLp (probeTest k f) pDual ν := by
  let tμ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure tμ := ⟨by simp [tμ]⟩
  have h : MemLp (fun z : Point ↦ f z.1) pDual ν := by
    rw [scalarStripMeasure_eq_prod]
    exact (hf.memLp_of_hasCompactSupport (μ := volume) hfC).comp_measurePreserving measurePreserving_fst
  have hg : Continuous (probeTest k f) :=
    (Complex.continuous_ofReal.comp (hf.comp continuous_fst)).mul (continuous_modeProbeMultiplier k)
  apply h.of_le hg.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [probeTest, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]

private def stripModeTestPairing (k : ℤ) (f : ℝ → ℝ) (hf : Continuous f)
    (hfC : HasCompactSupport f) : Target →L[ℝ] ℝ :=
  let g := memLp_probeTest k hf hfC
  Complex.reCLM.comp ((Lp.toDual ℂ ν pDual 4 (g.toLp (probeTest k f))).restrictScalars ℝ)

private theorem integrable_test_modeProbe (k : ℤ) {f : ℝ → ℝ} (hf : Continuous f)
    (hfC : HasCompactSupport f) (u : Target) :
    Integrable (fun z ↦ f z.1 * scalarStripModeProbe k u z) ν := by
  have hm := memLp_probeTest k hf hfC
  refine (hm.integrable_mul (Lp.memLp u)).re.congr ?_
  apply ae_of_all
  intro z
  change (probeTest k f z * u z).re = _
  simp only [probeTest, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, scalarStripModeProbe]

private theorem stripModeTestPairing_apply (k : ℤ) (f : ℝ → ℝ) (hf : Continuous f)
    (hfC : HasCompactSupport f) (u : Target) :
    stripModeTestPairing k f hf hfC u = ∫ z, f z.1 * scalarStripModeProbe k u z ∂ν := by
  let g := (memLp_probeTest k hf hfC).toLp (probeTest k f)
  change (Lp.toDual ℂ ν pDual 4 g u).re = _
  rw [Lp.toDual_apply]
  have hi := (Lp.memLp g).integrable_mul (Lp.memLp u)
  have hr : (∫ z, g z * u z ∂ν).re = ∫ z, (g z * u z).re ∂ν := (integral_re hi).symm
  rw [hr]
  apply integral_congr_ae
  filter_upwards [(memLp_probeTest k hf hfC).coeFn_toLp] with z hz
  change g z = probeTest k f z at hz
  rw [hz]
  simp only [probeTest, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, scalarStripModeProbe]

/-- The mode pairing of the exact completed scalar operator is the weak
longitudinal trajectory operator on the corresponding unweighted value. -/
theorem integral_scalarStripMode_weak (c : ℝ →ᵇ ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x : StripW1p δ scalarStripRealPlanes 4)
    (k : ℤ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ z, (φ z.1 * Real.exp (-δ * |z.1|)) * scalarStripModeProbe k (scalarStripOperator c δ 4 x) z ∂ν) +
      (∫ s, (deriv φ s - (scalarStripModeRate k + c s) * φ s) *
        scalarStripModeSlice k (stripSobolevValue δ hδ scalarStripRealPlanes 4 x) s) = 0 := by
  let freq := scalarStripModeRate k
  let b (s : ℝ) := deriv φ s - (freq + c s) * φ s
  have hb : Continuous b := (hφ.continuous_deriv (by simp)).sub
    ((continuous_const.add c.continuous).mul hφ.continuous)
  have hbC : HasCompactSupport b := hφC.deriv.sub hφC.mul_left
  let W (s : ℝ) := Real.exp (-δ * |s|)
  have hW : Continuous W := (continuous_const.mul continuous_abs).rexp
  let g (s : ℝ) := φ s * W s
  let f (s : ℝ) := b s * W s
  have hg : Continuous g := hφ.continuous.mul hW
  have hf : Continuous f := hb.mul hW
  have hgC : HasCompactSupport g := hφC.mul_right
  have hfC : HasCompactSupport f := hbC.mul_right
  let V₀ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let valL : Raw →L[ℝ] Target := V₀.compLpL 4 ν
  let D : Raw →L[ℝ] Target := Lp.operatorMultiplication 4 (exists_scalarStripCoefficient c).choose
  let L : Raw →L[ℝ] ℝ := (stripModeTestPairing k g hg hgC).comp D +
    (stripModeTestPairing k f hf hfC).comp valL
  have hL_core (a : Raw) (ha : a ∈ stripCore δ scalarStripRealPlanes 4) : L a = 0 := by
    obtain ⟨u, hu, huC, hTr, hau⟩ := exists_stripCore_contDiff_two_representative δ scalarStripRealPlanes 4 a ha
    let a₀ : StripW1p δ scalarStripRealPlanes 4 :=
      ⟨a, Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩
    change stripModeTestPairing k g hg hgC (D a) + stripModeTestPairing k f hf hfC (valL a) = 0
    rw [stripModeTestPairing_apply, stripModeTestPairing_apply,
      ← integral_add (integrable_test_modeProbe k hg hgC _) (integrable_test_modeProbe k hf hfC _)]
    have hDA : (D a : Point → ℂ) =ᵐ[ν]
        fun z ↦ (a z).2.1 + I * (a z).2.2 + c z.1 • (a z).1 := by
      have h : D a = scalarStripOperator c δ 4 a₀ := rfl
      rw [h]
      exact scalarStripOperator_ae c δ 4 a₀
    have hVA : (valL a : Point → ℂ) =ᵐ[ν] fun z ↦ (a z).1 := V₀.coeFn_compLpL a
    refine (integral_congr_ae ?_).trans (integral_scalarStripMode_core_ibp k u hu huC hTr φ hφ hφC)
    filter_upwards [hDA, hVA, hau, stripOpen_ae] with z hd hv hraw hz
    let P := modeAt k z.2
    let e := Real.exp (δ * |z.1|)
    have he : W z.1 * e = 1 := by
      dsimp only [W, e]
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hval : (valL a : Point → ℂ) z = e • u z := by
      rw [hv, hraw, stripJet, Prod.smul_mk]
    have hder : (D a : Point → ℂ) z = e •
        (fderiv ℝ u z (1, 0) + I * fderiv ℝ u z (0, 1) + c z.1 • u z) := by
      rw [hd, hraw]
      simp only [stripJet, Prod.smul_mk, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
      change e • fderiv ℝ u z (1, 0) + I * (e • fderiv ℝ u z (0, 1)) + c z.1 • (e • u z) = _
      simp only [Complex.real_smul, smul_add]
      ring
    change g z.1 * scalarStripModeProbe k (D a) z + f z.1 * scalarStripModeProbe k (valL a) z = _
    simp only [modeProbe_eq, hval, hder, map_add, map_smul, smul_eq_mul]
    change (φ z.1 * W z.1) * (e * (P (fderiv ℝ u z (1, 0)) + P (I * fderiv ℝ u z (0, 1)) +
      c z.1 * P (u z))) + (b z.1 * W z.1) * (e * P (u z)) =
        φ z.1 * (P (fderiv ℝ u z (1, 0)) + P (I * fderiv ℝ u z (0, 1))) +
        (deriv φ z.1 - freq * φ z.1) * P (u z)
    dsimp only [b]
    linear_combination
      (φ z.1 * (P (fderiv ℝ u z (1, 0)) + P (I * fderiv ℝ u z (0, 1)) +
        c z.1 * P (u z)) + (deriv φ z.1 - (freq + c z.1) * φ z.1) * P (u z)) * he
  have hker : (StripW1p δ scalarStripRealPlanes 4) ≤ L.toLinearMap.ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 fun a ha ↦ LinearMap.mem_ker.2 (hL_core a ha)) L.isClosed_ker
  have hLx : L x.val = 0 := LinearMap.mem_ker.1 (hker x.property)
  have hD : D x.val = scalarStripOperator c δ 4 x := rfl
  change stripModeTestPairing k g hg hgC (D x.val) + stripModeTestPairing k f hf hfC (valL x.val) = 0 at hLx
  rw [hD, stripModeTestPairing_apply, stripModeTestPairing_apply] at hLx
  let v := stripSobolevValue δ hδ scalarStripRealPlanes 4 x
  change (∫ z, g z.1 * scalarStripModeProbe k (scalarStripOperator c δ 4 x) z ∂ν) +
    (∫ s, b s * scalarStripModeSlice k v s) = 0
  have hValue : (∫ s, b s * scalarStripModeSlice k v s) =
      ∫ z, f z.1 * scalarStripModeProbe k (valL x.val) z ∂ν := by
    rw [← integral_mul_scalarStripModeSlice (p := 4) (q := pDual) (Lp.memLp v) k b hb hbC]
    apply integral_congr_ae
    filter_upwards [stripSobolevValue_ae δ hδ scalarStripRealPlanes 4 x, V₀.coeFn_compLpL x.val]
      with z hv hval
    change (v : Point → ℂ) z = W z.1 • (x.val z).1 at hv
    change (valL x.val : Point → ℂ) z = (x.val z).1 at hval
    simp only [modeProbe_eq, hv, hval, map_smul, smul_eq_mul, f, mul_assoc]
  rwa [hValue]

/-- A genuine kernel vector satisfies the projected homogeneous weak equation. -/
theorem scalarStripKernel_mode_weak (c : ℝ →ᵇ ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x : StripW1p δ scalarStripRealPlanes 4) (hx : scalarStripOperator c δ 4 x = 0)
    (k : ℤ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    ∫ s, (deriv φ s - (scalarStripModeRate k + c s) * φ s) *
      scalarStripModeSlice k (stripSobolevValue δ hδ scalarStripRealPlanes 4 x) s = 0 := by
  have h := integral_scalarStripMode_weak c δ hδ x k φ hφ hφC
  rw [hx] at h
  have h0 : ∫ z, (φ z.1 * Real.exp (-δ * |z.1|)) * scalarStripModeProbe k (0 : Target) z ∂ν = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 4 ν] with z hz
    simp only [scalarStripModeProbe, hz, Pi.zero_apply, mul_zero, Complex.zero_re]
  rwa [h0, zero_add] at h

end JainFirst.Native.StripAnalysis

