module

public import JainFirst.NativeInterface.PolygonEndJet
public import JainFirst.NativeInterface.PolygonEndDifferentialSmall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A test can move down the output cylinder with exactly its original weighted
raw jet norm. A fixed interior patch retains nonzero transverse derivative. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

/-- A fixed test profile in the middle of the negative half-strip. -/
def polygonEndTestCentre : ℂ := -1 + (1 / 2 : ℂ) * Complex.I

def polygonEndTestBump : ContDiffBump polygonEndTestCentre where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def polygonEndTestProfile (z : ℂ) : ℝ := polygonEndTestBump z * z.im

theorem contDiff_polygonEndTestProfile : ContDiff ℝ ∞ polygonEndTestProfile :=
  polygonEndTestBump.contDiff.mul Complex.imCLM.contDiff

theorem tsupport_polygonEndTestProfile :
    tsupport polygonEndTestProfile ⊆ closedBall polygonEndTestCentre (1 / 8) := by
  change tsupport polygonEndTestProfile ⊆ closedBall polygonEndTestCentre polygonEndTestBump.rOut
  rw [← polygonEndTestBump.tsupport_eq]
  exact closure_mono fun z hz ↦ fun h ↦ hz (by simp [polygonEndTestProfile, h])

theorem fderiv_polygonEndTestProfile_imag {z : ℂ}
    (hz : z ∈ ball polygonEndTestCentre (1 / 16)) :
    fderiv ℝ polygonEndTestProfile z Complex.I = 1 := by
  have hEq : polygonEndTestProfile =ᶠ[𝓝 z] Complex.imCLM := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [polygonEndTestProfile, polygonEndTestBump.one_of_mem_closedBall (ball_subset_closedBall hw),
      one_mul]
    rfl
  rw [hEq.fderiv_eq, Complex.imCLM.fderiv]
  rfl

/-- The inverse growing weight compensates exactly for longitudinal translation. -/
def polygonEndWeightedTranslate (δ s : ℝ) (η : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.exp (δ * z.re) * η (z + (s : ℂ))

theorem contDiff_polygonEndWeightedTranslate {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (δ s : ℝ) :
    ContDiff ℝ ∞ (polygonEndWeightedTranslate δ s η) := by
  exact (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
    (hη.comp (contDiff_id.add contDiff_const))

/-- The original three weighted slots after moving a compact test along the output. -/
def polygonEndUntranslatedJet (δ : ℝ) (η : ℂ → ℝ) (z : ℂ) : ℝ × ℝ × ℝ :=
  (η z, fderiv ℝ η z 1 + δ * η z, fderiv ℝ η z Complex.I)

theorem polygonEndJet_weightedTranslate {η : ℂ → ℝ} {δ s : ℝ} {z : ℂ}
    (hη : DifferentiableAt ℝ η (z + (s : ℂ))) (hz : z.re < 0) :
    polygonEndJet δ (polygonEndWeightedTranslate δ s η) z =
      polygonEndUntranslatedJet δ η (z + (s : ℂ)) := by
  have hw := (Real.hasDerivAt_exp (δ * z.re)).comp_hasFDerivAt z
    ((Complex.reCLM.hasFDerivAt (x := z)).const_smul δ)
  have hg := hη.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (s : ℂ))
  change HasFDerivAt (fun w : ℂ ↦ Real.exp (δ * w.re)) _ z at hw
  change HasFDerivAt (fun w : ℂ ↦ η (w + (s : ℂ))) _ z at hg
  have hD := (hw.mul hg).fderiv
  change fderiv ℝ (polygonEndWeightedTranslate δ s η) z = _ at hD
  have hW : Real.exp (δ * |z.re|) * Real.exp (δ * z.re) = 1 := by
    rw [← Real.exp_add, abs_of_neg hz, mul_neg, neg_add_cancel, Real.exp_zero]
  unfold polygonEndJet polygonEndUntranslatedJet
  rw [hD]
  apply Prod.ext
  · change Real.exp (δ * |z.re|) * (Real.exp (δ * z.re) * η (z + (s : ℂ))) = _
    rw [← mul_assoc, hW, one_mul]
  · apply Prod.ext
    · simp only [Prod.smul_mk, smul_eq_mul, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply,
        Complex.reCLM_apply, Complex.one_re, mul_one]
      calc
        _ = (Real.exp (δ * |z.re|) * Real.exp (δ * z.re)) *
            (fderiv ℝ η (z + (s : ℂ)) 1 + δ * η (z + (s : ℂ))) := by ring
        _ = _ := by rw [hW, one_mul]
    · simp only [Prod.smul_mk, smul_eq_mul, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply,
        Complex.reCLM_apply, Complex.I_re, mul_zero, add_zero]
      rw [← mul_assoc, hW, one_mul]

end JainFirst.NativeInterface
