module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The exact endpoint primitive correction for a sheared cap

Integrating the literal density gives a correction depending only on the two
radial edges. In particular no derivative of a continuation strip is assumed
uniformly bounded across its moduli space.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace JainFirst.Floer.PlanarGraphContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "T" => Icc (0 : ℝ) 1

/-- A continuously differentiable planar map has continuous area density. -/
theorem continuous_areaDensity {f : Point → Point} (hf : ContDiff ℝ 1 f) :
    Continuous (areaDensity f) := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact ((hD.clm_apply continuous_const).fst.mul
    (hD.clm_apply continuous_const).snd).sub
      ((hD.clm_apply continuous_const).snd.mul
        (hD.clm_apply continuous_const).fst)

/-- Fubini with the radial variable integrated first on the actual cap square. -/
theorem integral_cap_square_eq_iterated {g : Point → ℝ} (hg : Continuous g) :
    (∫ z in T ×ˢ T, g z) = ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, g (r, t) := by
  have hi : IntegrableOn g (T ×ˢ T) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hip : Integrable g
      ((volume.restrict T).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have h := integral_prod_symm g hip
  simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using h

/-- Exact area transformation of the cap under the endpoint shear. The clock
may be the literal flattening used by the radial-cap construction. -/
theorem integral_areaDensity_endpointCapShear {σ₀ σ₁ θ : ℝ → ℝ} {e : ℝ}
    {f : Point → Point} (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hθ : ContDiff ℝ 1 θ) (hf : ContDiff ℝ 1 f) :
    (∫ z in T ×ˢ T, areaDensity (endpointCapShear σ₀ σ₁ θ e f) z) =
      (∫ z in T ×ˢ T, areaDensity f z) +
        e * ∫ t in (0 : ℝ)..1, deriv θ t *
          (primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1) := by
  let g : Point → ℝ := fun z ↦
    e * deriv θ z.2 * (σ₁ (f z).1 - σ₀ (f z).1) * (fderiv ℝ f z (1, 0)).1
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hg : Continuous g :=
    ((continuous_const.mul ((hθ.continuous_deriv le_rfl).comp continuous_snd)).mul
      ((h₁.continuous.comp hf.continuous.fst).sub
        (h₀.continuous.comp hf.continuous.fst))).mul
      (hD.clm_apply continuous_const).fst
  have heq : areaDensity (endpointCapShear σ₀ σ₁ θ e f) = fun z ↦ areaDensity f z + g z := by
    funext z
    exact areaDensity_endpointCapShear (h₀.differentiable one_ne_zero)
      (h₁.differentiable one_ne_zero) (hθ.differentiable one_ne_zero) (hf.differentiable one_ne_zero) z
  rw [heq, integral_add
    ((continuous_areaDensity hf).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  congr 1
  rw [integral_cap_square_eq_iterated hg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hder (r : ℝ) :
      HasDerivAt (fun r ↦ e * deriv θ t * primitive σ₀ σ₁ (f (r, t)).1)
        (g (r, t)) r := by
    have hline : HasDerivAt (fun q : ℝ ↦ (q, t)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
    have hX : HasDerivAt (fun r ↦ (f (r, t)).1)
        (fderiv ℝ f (r, t) (1, 0)).1 r := by
      have h := ((hf.differentiable one_ne_zero (r, t)).hasFDerivAt.fst).comp_hasDerivAt r hline
      exact h
    convert ((hasDerivAt_primitive h₀.continuous h₁.continuous (f (r, t)).1).comp r hX).const_mul
      (e * deriv θ t) using 1
    dsimp [g]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hder r) ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
  exact hFTC.trans (by ring)

end JainFirst.Floer.PlanarGraphContinuation
