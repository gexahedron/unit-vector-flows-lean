module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate
import all Mathlib.Analysis.Complex.Circle
import all Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The exact Cartesian rule for an arbitrary displaced moving hemisphere.
In its true fibre derivative the entire remaining nonlinear contribution
is the square of the state times the fixed derivative of the coefficient. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 135000

local notation "α" => roundTorusMovingHemisphereDiscCoeff
local notation "c(" a "," z "," s ")" => (a : ℂ) * I / (1 - α z * s) ^ 2

/-- Fixed, globally smooth coefficient of the exact native quadratic defect. -/
def roundTorusMovingHemisphereDiscCartesianCoeff (z : ℂ) : ℂ :=
  fderiv ℝ α z I - I * fderiv ℝ α z 1

theorem contDiff_roundTorusMovingHemisphereDiscCartesianCoeff :
    ContDiff ℝ ∞ roundTorusMovingHemisphereDiscCartesianCoeff := by
  have hd := contDiff_roundTorusMovingHemisphereDiscCoeff.contDiff_fderiv_apply
    (m := ∞) (by simp)
  have he (r : ℂ) : ContDiff ℝ ∞ (fun z : ℂ ↦ fderiv ℝ α z r) :=
    hd.comp (contDiff_id.prodMk contDiff_const)
  exact (he I).sub (contDiff_const.mul (he 1))

theorem hasFDerivAt_roundTorusMovingHemisphereDiscCoordinate_comp (a : Circle)
    {ξ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hξ : HasFDerivAt ξ A z)
    (hs : ‖ξ z‖ < 1) :
    HasFDerivAt (fun w : ℂ ↦ roundTorusMovingHemisphereDiscCoordinate a w (ξ w))
      ((a : ℂ) • ContinuousLinearMap.id ℝ ℂ +
        c(a,z,(ξ z)) • (A + (ξ z) ^ 2 • fderiv ℝ α z)) z := by
  let d : ℂ → ℂ := fun w ↦ 1 - α w * ξ w
  have hn : d z ≠ 0 := roundTorusMovingHemisphereDiscCoordinate_denominator_ne z (ξ z) hs
  have hα := (contDiff_roundTorusMovingHemisphereDiscCoeff.differentiable (by simp) z).hasFDerivAt
  have hD : HasFDerivAt d (-(α z • A + ξ z • fderiv ℝ α z)) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) z).sub (hα.mul hξ)
    rw [zero_sub] at h
    convert h using 1
  have hV := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp z hD
  have hQ := hξ.fun_mul hV
  have hz : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have h := (hz.add (hQ.const_mul I)).const_mul (a : ℂ)
  have he : (fun y : ℂ ↦ (a : ℂ) * ((fun w : ℂ ↦ w) +
      (fun w : ℂ ↦ I * (ξ w * ((Inv.inv : ℂ → ℂ) ∘ d) w))) y) =
      fun w : ℂ ↦ roundTorusMovingHemisphereDiscCoordinate a w (ξ w) := by
    funext w
    change (a : ℂ) * (w + I * (ξ w * (d w)⁻¹)) = _
    unfold roundTorusMovingHemisphereDiscCoordinate
    rw [div_eq_mul_inv, mul_assoc]
  rw [he] at h
  convert h using 1
  ext w
  simp only [add_apply, smul_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  change (a : ℂ) * w + (a : ℂ) * I / (d z) ^ 2 *
      (A w + (ξ z) ^ 2 * fderiv ℝ α z w) =
    (a : ℂ) * (w + I * (ξ z * -( (d z)⁻¹ *
      - (α z * A w + ξ z * fderiv ℝ α z w) * (d z)⁻¹) + (d z)⁻¹ * A w))
  field_simp [hn]
  dsimp only [d]
  ring

/-- Exact differential after subtracting the round source complex structure. -/
theorem roundTorusMovingHemisphereDiscCoordinate_cartesian (a : Circle)
    {ξ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hξ : HasFDerivAt ξ A z)
    (hs : ‖ξ z‖ < 1) :
    let D := fderiv ℝ (fun w : ℂ ↦ roundTorusMovingHemisphereDiscCoordinate a w (ξ w)) z
    D I - I * D 1 = c(a,z,(ξ z)) *
      (A I - I * A 1 + (ξ z) ^ 2 * roundTorusMovingHemisphereDiscCartesianCoeff z) := by
  dsimp only
  rw [(hasFDerivAt_roundTorusMovingHemisphereDiscCoordinate_comp a hξ hs).fderiv]
  simp only [roundTorusMovingHemisphereDiscCartesianCoeff, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

end JainFirst.NativeInterface.V2
