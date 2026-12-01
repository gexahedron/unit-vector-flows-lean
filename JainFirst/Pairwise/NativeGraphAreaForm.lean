module

public import JainFirst.Pairwise.NativeGraphAreaChart
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- The derivative of the actual graph-area chart, in its ambient complex coordinates. -/
def graphAreaChartDerivative (F : ℝ → ℝ) (σ : ℝ) (ν : ℂ)
    (z v : TraceCotangent) : ℂ × ℂ :=
  (ν * ((v.1.1 : ℂ) + Complex.I * (v.2 (1, 0) : ℂ)),
   ν * (((σ * deriv F z.1.2 * v.1.2 + v.2 (0, 1) : ℝ) : ℂ) -
     Complex.I * (v.1.2 : ℂ)))

theorem graphAreaChart_hasDerivAt_line {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) (z v : TraceCotangent) :
    HasDerivAt (fun s : ℝ => graphAreaChart F σ ν (z + s • v))
      (graphAreaChartDerivative F σ ν z v) 0 := by
  have hv (c d : ℝ) : HasDerivAt (fun s : ℝ => c + s * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hF0 : HasDerivAt F (deriv F z.1.2) (z.1.2 + (0 : ℝ) * v.1.2) := by
    simpa using (hF.differentiable (by simp) z.1.2).hasDerivAt
  have hf := (hF0.comp (0 : ℝ) (hv z.1.2 v.1.2)).const_mul σ
  have hleft := ((hv z.1.1 v.1.1).ofReal_comp.add
    ((hv (z.2 (1, 0)) (v.2 (1, 0))).ofReal_comp.const_mul Complex.I)).const_mul ν
  have hright := ((hf.add (hv (z.2 (0, 1)) (v.2 (0, 1)))).ofReal_comp.sub
    ((hv z.1.2 v.1.2).ofReal_comp.const_mul Complex.I)).const_mul ν
  convert hleft.prodMk hright using 1
  · ext s <;> simp [graphAreaChart]
  · simp only [graphAreaChartDerivative]
    congr 2
    push_cast
    ring

theorem graphAreaChart_fderiv_apply {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) (z v : TraceCotangent) :
    fderiv ℝ (graphAreaChart F σ ν) z v = graphAreaChartDerivative F σ ν z v := by
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd := ((contDiff_graphAreaChart hF σ ν).differentiable (by simp) z).hasFDerivAt
  have hd0 : HasFDerivAt (graphAreaChart F σ ν)
      (fderiv ℝ (graphAreaChart F σ ν) z) (z + (0 : ℝ) • v) := by simpa using hd
  have hd' := hd0.comp_hasDerivAt (0 : ℝ) hl
  exact hd'.unique (graphAreaChart_hasDerivAt_line hF σ ν z v)

theorem complexArea_unit_mul {ν : ℂ} (hν : Complex.normSq ν = 1) (z w : ℂ) :
    stdComplexSymplecticForm (ν * z) (ν * w) = stdComplexSymplecticForm z w := by
  simp only [stdComplexSymplecticForm_apply, Complex.mul_re, Complex.mul_im]
  have h : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hν
  linear_combination (z.re * w.im - z.im * w.re) * h

/-- The actual smooth product of the two standard complex area forms. -/
abbrev nativeComplexPairForm :=
  SmoothTwoForm.prod stdComplexSymplecticForm.constSmooth stdComplexSymplecticForm.constSmooth

/-- Insert Euclidean coordinates using the actual native product tangent equivalence. -/
def nativeComplexPairTangent (z v : ℂ × ℂ) :
    TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) z :=
  (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) z).symm (v.1, v.2)

theorem nativeComplexPairForm_eval (z v w : ℂ × ℂ) :
    (show ℝ from nativeComplexPairForm.eval₂ z
      (nativeComplexPairTangent z v) (nativeComplexPairTangent z w)) =
      stdComplexSymplecticForm v.1 w.1 + stdComplexSymplecticForm v.2 w.2 := by
  unfold nativeComplexPairTangent nativeComplexPairForm
  rw [SmoothTwoForm.eval₂_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [SymplecticForm.constSmooth_apply]

/-- The area chart has the actual cotangent form as pullback; the derivative of
the rounded profile cancels without any bound or convexity hypothesis. -/
theorem graphAreaChart_area {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) (z v w : TraceCotangent) :
    (show ℝ from nativeComplexPairForm.eval₂ (graphAreaChart F σ ν z)
      (nativeComplexPairTangent (graphAreaChart F σ ν z)
        (fderiv ℝ (graphAreaChart F σ ν) z v))
      (nativeComplexPairTangent (graphAreaChart F σ ν z)
        (fderiv ℝ (graphAreaChart F σ ν) z w))) = traceCotangentForm v w := by
  rw [nativeComplexPairForm_eval, graphAreaChart_fderiv_apply hF,
    graphAreaChart_fderiv_apply hF]
  simp only [graphAreaChartDerivative, complexArea_unit_mul hν]
  simp only [stdComplexSymplecticForm_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, add_zero, zero_add, mul_zero]
  rw [traceCotangentForm, traceCovector_apply w.2 v.1, traceCovector_apply v.2 w.1]
  ring

end JainFirst.Pairwise.GraphTrace
