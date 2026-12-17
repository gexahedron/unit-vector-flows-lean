module

public import JainFirst.Floer.PolygonResidualFrame
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import all JainFirst.Floer.Polygon

/-!
# The original polygon energy in conformal end coordinates

The perturbed two-form density gains the actual squared conformal
Jacobian. Mathlib's change-of-variables theorem then transfers finite
energy; no cylindrical integrability assumption is added to a polygon.
-/

public noncomputable section

open Complex Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Polygon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}

/-- The full Hamiltonian-perturbed area transforms by the conformal Jacobian. -/
theorem PolygonData.energyDensity_conformalDirection (Q : PolygonData d form)
    (u : ℂ → M) (z a : ℂ) :
    form.eval₂ (u z) (Q.derivative u z a) (Q.derivative u z (Complex.I * a)) =
      Complex.normSq a * Q.energyDensity u z := by
  rw [Q.derivative_re_im u z a, Q.derivative_re_im u z (Complex.I * a)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_left,
    SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_self,
    smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [SmoothBundleForm.eval₂_swap form (u z) (Q.derivative u z Complex.I)
    (Q.derivative u z 1)]
  simp only [PolygonData.energyDensity, Complex.normSq_apply]
  ring

end Polygon

private theorem det_complexSourceMultiplier (a : ℂ) :
    (((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).det) = Complex.normSq a := by
  rw [ContinuousLinearMap.det]
  change ((a • LinearMap.id).restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, LinearMap.det_id]
  simp only [Module.finrank_self, pow_one, mul_one]

/-- Finite energy pulls back with the actual complex Jacobian. -/
theorem integrableOn_complexConformal_pullback {U : Set ℂ} (hU : MeasurableSet U)
    {f : ℂ → ℂ} {a : ℂ → ℂ}
    (hf : ∀ z ∈ U, HasFDerivWithinAt f
      ((a z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) U z)
    (hinj : InjOn f U) {g : ℂ → ℝ} (hg : IntegrableOn g (f '' U)) :
    IntegrableOn (fun z ↦ Complex.normSq (a z) * g (f z)) U := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hU hf hinj g).mp hg
  simpa only [det_complexSourceMultiplier, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul] using h

end JainFirst.Floer
