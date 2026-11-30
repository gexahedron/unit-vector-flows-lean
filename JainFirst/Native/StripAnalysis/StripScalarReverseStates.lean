module

public import JainFirst.Native.StripAnalysis.StripScalarDualPair
public import JainFirst.Native.StripAnalysis.StripScalarModalProfile
public import JainFirst.Native.StripAnalysis.StripScalarModeWeak
import all JainFirst.Native.StripAnalysis.StripScalarCrossingRange
import all JainFirst.Native.StripAnalysis.StripScalarModeWeak
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.Native.BlockF2ClosedCore
import JainFirst.Analysis.StripExponentialLp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Actual reverse-mode profiles are genuine conjugate-exponent annihilators. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (exists_stripCore_contDiff_two_representative stripOpen_ae
  stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "DualLp" => Lp ℂ pDual μStrip
local notation "P" => scalarStripRealPlanes
local notation "Raw" => Lp (ℂ × ℂ × ℂ) 4 μStrip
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

/-- The exact logarithmic profile of a reverse mode in the actual equation dual. -/
@[expose] def scalarStripReverseExponent (q : ℝ → ℝ) (δ : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  scalarStripModePrimitive q k s - δ * |s|

theorem continuous_scalarStripReverseExponent {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (δ : ℝ) (k : ℤ) : Continuous (scalarStripReverseExponent q δ k) :=
  (contDiff_scalarStripModePrimitive hq k).continuous.sub (continuous_const.mul continuous_abs)

private theorem memLp_scalarStripReverseMode
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ R left right : ℝ} (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    {k : ℤ} (hk : k ∈ scalarStripReverseModes left right)
    (hl : δ < |scalarStripModeRate k + left|) (hr : δ < |scalarStripModeRate k + right|) :
    MemLp (scalarStripModeField k (fun s ↦ Real.exp (scalarStripReverseExponent q δ k s))) pDual μStrip := by
  let B := scalarStripModePrimitive q k
  let b := scalarStripModePotential q k
  let rate := min |scalarStripModeRate k + left| |scalarStripModeRate k + right|
  have hsign : scalarStripModeRate k + right < 0 ∧ 0 < scalarStripModeRate k + left := hk
  have hl' : -(scalarStripModeRate k + left) ≤ -rate := by
    have h : rate ≤ scalarStripModeRate k + left :=
      (min_le_left _ _).trans_eq (abs_of_pos hsign.2)
    exact neg_le_neg h
  have hr' : rate ≤ -(scalarStripModeRate k + right) :=
    (min_le_right _ _).trans_eq (abs_of_neg hsign.1)
  have hB (s : ℝ) : HasDerivAt (-B) (-(b s)) s :=
    (hasDerivAt_scalarStripModePrimitive q.continuous k s).neg
  obtain ⟨C, hC, hTail⟩ := exists_scalarExp_firstJet_decay_of_affineTails (-B) (-b) hB hl' hr'
    (fun s hs ↦ by change -B s = _; rw [show B s = _ from scalarStripModePrimitive_left q.continuous k hleft hs]
                   simp only [Pi.neg_apply]; ring)
    (fun s hs ↦ by change -B s = _; rw [show B s = _ from scalarStripModePrimitive_right q.continuous k hright hs]
                   simp only [Pi.neg_apply]; ring)
    (fun s hs ↦ congrArg (fun x ↦ -(scalarStripModeRate k + x)) (hleft s hs))
    (fun s hs ↦ congrArg (fun x ↦ -(scalarStripModeRate k + x)) (hright s hs))
  have hCont : Continuous (scalarStripModeField k (fun s ↦ Real.exp (scalarStripReverseExponent q δ k s))) :=
    (Complex.continuous_ofReal.comp
    ((continuous_scalarStripReverseExponent hq δ k).rexp.comp continuous_fst)).mul
      ((contDiff_scalarStripMode k).continuous.comp continuous_snd)
  apply JainFirst.Analysis.memLp_strip_of_exp_decay hCont.continuousOn
    (C := C) (R := R) (hδ.trans_lt (lt_min hl hr)) ?_ pDual
  intro z hz hs
  simp only [scalarStripModeField, norm_mul, Complex.norm_real, norm_scalarStripMode, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have he : Real.exp (scalarStripReverseExponent q δ k z.1) ≤ Real.exp (B z.1) := by
    apply Real.exp_le_exp.mpr
    exact sub_le_self _ (mul_nonneg hδ (abs_nonneg _))
  exact he.trans ((le_add_of_nonneg_right (norm_nonneg (deriv (fun s ↦ Real.exp (-(-B) s)) z.1))).trans
    (by simpa only [Pi.neg_apply, neg_neg, Real.norm_of_nonneg (Real.exp_pos _).le] using hTail z.1 hs))

private theorem exists_exp_test_through_support {u : Point → ℂ} (huC : HasCompactSupport u)
    {B b : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (hD : ∀ s, HasDerivAt B (b s) s) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ z ∈ tsupport u, φ z.1 = Real.exp (B z.1) ∧ deriv φ z.1 = Real.exp (B z.1) * b z.1 := by
  obtain ⟨R, hR⟩ := huC.isBounded.subset_closedBall (0 : Point)
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := max R 0 + 1
      rOut := max R 0 + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let φ (s : ℝ) := χ s * Real.exp (B s)
  refine ⟨φ, χ.contDiff.mul hB.exp, χ.hasCompactSupport.mul_right, fun z hz ↦ ?_⟩
  have hball : z.1 ∈ ball (0 : ℝ) χ.rIn := by
    have hzR := hR hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hzR
    rw [mem_ball, dist_zero_right]
    exact ((le_max_left ‖z.1‖ ‖z.2‖).trans (hzR.trans (le_max_left R 0))).trans_lt (lt_add_one _)
  have he : φ =ᶠ[𝓝 z.1] fun s ↦ Real.exp (B s) := by
    filter_upwards [isOpen_ball.mem_nhds hball] with s hs
    change χ s * Real.exp (B s) = _
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hs), one_mul]
  exact ⟨he.self_of_nhds, he.deriv_eq.trans (hD z.1).exp.deriv⟩

private theorem scalarStripReverseMode_mem_annihilator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℤ)
    (η : DualLp) (hη : (η : Point → ℂ) =ᵐ[μStrip]
      scalarStripModeField k (fun s ↦ Real.exp (scalarStripReverseExponent q δ k s))) :
    η ∈ scalarStripDualAnnihilator q δ := by
  let D := scalarStripOperator q δ 4
  let D₀ : Raw →L[ℝ] StripLp (E := ℂ) 4 :=
    Lp.operatorMultiplication 4 (exists_scalarStripCoefficient q).choose
  let L : Raw →L[ℝ] ℝ := (scalarStripDualPair η).comp D₀
  let B := scalarStripModePrimitive q k
  let b := scalarStripModePotential q k
  have hCore (a : Raw) (ha : a ∈ stripCore δ P 4) : L a = 0 := by
    let x : StripW1p δ P 4 := ⟨a, Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩
    obtain ⟨u, hu, huC, hTrace, hRaw⟩ := exists_stripCore_contDiff_two_representative δ P 4 a ha
    obtain ⟨φ, hφ, hφC, hφu⟩ := exists_exp_test_through_support huC
      (contDiff_scalarStripModePrimitive hq k) (hasDerivAt_scalarStripModePrimitive q.continuous k)
    have hω := integral_scalarStripMode_weak q δ hδ x k φ hφ hφC
    let V := stripSobolevValue δ hδ P 4 x
    let g (s : ℝ) := deriv φ s - (scalarStripModeRate k + q s) * φ s
    have hg : Continuous g := (hφ.continuous_deriv (by simp)).sub
      ((continuous_const.add q.continuous).mul hφ.continuous)
    have hgC : HasCompactSupport g := hφC.deriv.sub hφC.mul_left
    have hSecond : (∫ s, g s * scalarStripModeSlice k V s) = 0 := by
      rw [← integral_mul_scalarStripModeSlice (p := 4) (q := pDual) (Lp.memLp V) k g hg hgC]
      apply integral_eq_zero_of_ae
      filter_upwards [hRaw, stripSobolevValue_ae δ hδ P 4 x] with z hr hv
      by_cases hz : z ∈ tsupport u
      · obtain ⟨h₁, h₂⟩ := hφu z hz
        have h0 : g z.1 = 0 := by
          dsimp only [g]
          rw [h₁, h₂]
          change Real.exp (B z.1) * b z.1 - b z.1 * Real.exp (B z.1) = 0
          ring
        rw [h0, zero_mul, Pi.zero_apply]
      · have h0 : u z = 0 := image_eq_zero_of_notMem_tsupport hz
        change V z = Real.exp (-δ * |z.1|) • (a z).1 at hv
        simp [scalarStripModeProbe, hv, hr, stripJet, h0]
    have hFirst :
        (∫ z, ⟪η z, D x z⟫ ∂μStrip) =
          ∫ z, (φ z.1 * Real.exp (-δ * |z.1|)) * scalarStripModeProbe k (D x) z ∂μStrip := by
      apply integral_congr_ae
      filter_upwards [hη, hRaw, scalarStripOperator_ae q δ 4 x, stripOpen_ae] with z he hr hd hzStrip
      rw [he, real_inner_comm, real_inner_scalarStripModeField_eq]
      by_cases hz : z ∈ tsupport u
      · rw [(hφu z hz).1, scalarStripReverseExponent, sub_eq_add_neg, Real.exp_add, neg_mul]
      · have h0 : u z = 0 := image_eq_zero_of_notMem_tsupport hz
        have h1 : fderiv ℝ u z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (tsupport_fderiv_subset ℝ hm))
        have hd0 : D x z = 0 := by
          change D x z = (a z).2.1 + I * (a z).2.2 + q z.1 • (a z).1 at hd
          rw [hd, hr]
          simp [stripJet, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzStrip), h0, h1]
        simp [scalarStripModeProbe, hd0]
    change scalarStripDualPair η (D x) = 0
    rw [scalarStripDualPair_apply, hFirst]
    change (∫ z, (φ z.1 * Real.exp (-δ * |z.1|)) * scalarStripModeProbe k (D x) z ∂μStrip) +
      (∫ s, g s * scalarStripModeSlice k V s) = 0 at hω
    rwa [hSecond, add_zero] at hω
  have hW : StripW1p δ P 4 ≤ L.ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 fun a ha ↦ LinearMap.mem_ker.2 (hCore a ha)) L.isClosed_ker
  apply (mem_scalarStripDualAnnihilator q δ η).2
  intro x
  rw [← scalarStripDualPair_apply]
  exact LinearMap.mem_ker.1 (hW x.property)

/-- Every reverse-decaying integer mode has a genuine (L^{4/3})
annihilator representative with that exact transverse profile. -/
theorem exists_scalarStripReverseMode_annihilator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ R left right : ℝ} (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    {k : ℤ} (hk : k ∈ scalarStripReverseModes left right)
    (hl : δ < |scalarStripModeRate k + left|) (hr : δ < |scalarStripModeRate k + right|) :
    ∃ η : scalarStripDualAnnihilator q δ,
      (η.val : Point → ℂ) =ᵐ[μStrip] scalarStripModeField k
        (fun s ↦ Real.exp (scalarStripReverseExponent q δ k s)) := by
  let f := scalarStripModeField k (fun s ↦ Real.exp (scalarStripReverseExponent q δ k s))
  let hf := memLp_scalarStripReverseMode q hq hδ hleft hright hk hl hr
  obtain h := hf.coeFn_toLp (f := f)
  exact ⟨⟨hf.toLp f, scalarStripReverseMode_mem_annihilator q hq hδ k _ h⟩, h⟩

end JainFirst.Native.StripAnalysis

