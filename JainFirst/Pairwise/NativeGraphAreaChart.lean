module

public import JainFirst.Pairwise.ConcreteFlattenedGraph
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- Coordinate evaluation of a real covector on the two-dimensional base. -/
theorem traceCovector_apply (L : TraceBase →L[ℝ] ℝ) (v : TraceBase) :
    L v = L (1, 0) * v.1 + L (0, 1) * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  calc
    L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L hv
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      change v.1 * L (1, 0) + v.2 * L (0, 1) = _
      ring

/-- The actual global graph-area chart, in the two complex ambient coordinates. -/
def graphAreaChart (F : ℝ → ℝ) (σ : ℝ) (ν : ℂ) (z : TraceCotangent) : ℂ × ℂ :=
  (ν * ((z.1.1 : ℂ) + Complex.I * (z.2 (1, 0) : ℂ)),
   ν * (((σ * F z.1.2 + z.2 (0, 1) : ℝ) : ℂ) - Complex.I * (z.1.2 : ℂ)))

/-- The explicit inverse reads the real and imaginary parts after unrotating. -/
def graphAreaChartInv (F : ℝ → ℝ) (σ : ℝ) (ν : ℂ) (w : ℂ × ℂ) : TraceCotangent :=
  (((ν⁻¹ * w.1).re, -(ν⁻¹ * w.2).im),
    (ν⁻¹ * w.1).im • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((ν⁻¹ * w.2).re - σ * F (-(ν⁻¹ * w.2).im)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem graphAreaChart_left_inv (F : ℝ → ℝ) (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (z : TraceCotangent) : graphAreaChartInv F σ ν (graphAreaChart F σ ν z) = z := by
  have hi (w : ℂ) : ν⁻¹ * (ν * w) = w := by simp [hν]
  apply Prod.ext
  · simp [graphAreaChartInv, graphAreaChart, hi]
  · apply ContinuousLinearMap.ext
    intro v
    simp [graphAreaChartInv, graphAreaChart, hi, traceCovector_apply z.2 v]

theorem graphAreaChart_right_inv (F : ℝ → ℝ) (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (w : ℂ × ℂ) : graphAreaChart F σ ν (graphAreaChartInv F σ ν w) = w := by
  have hi (z : ℂ) : ν * (ν⁻¹ * z) = z := by simp [hν]
  apply Prod.ext
  · simp only [graphAreaChart, graphAreaChartInv, add_apply, smul_apply]
    change ν * (((ν⁻¹ * w.1).re : ℂ) +
      Complex.I * (((ν⁻¹ * w.1).im * 1 +
        ((ν⁻¹ * w.2).re - σ * F (-(ν⁻¹ * w.2).im)) * 0 : ℝ) : ℂ)) = w.1
    simp only [mul_one, mul_zero, add_zero]
    rw [mul_comm Complex.I, Complex.re_add_im, hi]
  · simp only [graphAreaChart, graphAreaChartInv, add_apply, smul_apply]
    change ν * (((σ * F (-(ν⁻¹ * w.2).im) +
        ((ν⁻¹ * w.1).im * 0 +
          ((ν⁻¹ * w.2).re - σ * F (-(ν⁻¹ * w.2).im)) * 1) : ℝ) : ℂ) -
          Complex.I * ((-(ν⁻¹ * w.2).im : ℝ) : ℂ)) = w.2
    simp only [mul_zero, mul_one, zero_add]
    have he : (((σ * F (-(ν⁻¹ * w.2).im) +
        ((ν⁻¹ * w.2).re - σ * F (-(ν⁻¹ * w.2).im)) : ℝ) : ℂ) -
          Complex.I * ((-(ν⁻¹ * w.2).im : ℝ) : ℂ)) = ν⁻¹ * w.2 := by
      push_cast
      convert Complex.re_add_im (ν⁻¹ * w.2) using 1; ring
    exact (congrArg (ν * ·) he).trans (hi w.2)

theorem contDiff_graphAreaChart {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) : ContDiff ℝ ∞ (graphAreaChart F σ ν) := by
  unfold graphAreaChart
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have he (v : TraceBase) : ContDiff ℝ ∞ (fun z : TraceCotangent => z.2 v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp contDiff_snd
  fun_prop

theorem contDiff_graphAreaChartInv {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) : ContDiff ℝ ∞ (graphAreaChartInv F σ ν) := by
  unfold graphAreaChartInv
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fun_prop

/-- A global smooth inverse chart; no inverse function or chart-compatibility
certificate is supplied as a premise. -/
def graphAreaDiffeomorph {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) (hν : ν ≠ 0) :
    TraceCotangent ≃ₘ⟮𝓘(ℝ, TraceCotangent), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ where
  toFun := graphAreaChart F σ ν
  invFun := graphAreaChartInv F σ ν
  left_inv := graphAreaChart_left_inv F σ hν
  right_inv := graphAreaChart_right_inv F σ hν
  contMDiff_toFun := (contDiff_graphAreaChart hF σ ν).contMDiff
  contMDiff_invFun := (contDiff_graphAreaChartInv hF σ ν).contMDiff

end JainFirst.Pairwise.GraphTrace
