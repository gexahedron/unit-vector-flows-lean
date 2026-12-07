module

public import JainFirst.Floer.PlanarGraphContinuation
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Area of endpoint caps under the actual transverse planar shear

The shear straightening a moving lower boundary depends on the transverse
coordinate. It therefore changes the area of a cap by an endpoint primitive
term. The calculation retains the complete endpoint path, which need not be
constant after straightening.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

namespace JainFirst.Floer.PlanarGraphContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ

/-- Pull back a cap by the endpoint shear, using the same transverse clock
as its attaching slice. -/
def endpointCapShear (σ₀ σ₁ θ : ℝ → ℝ) (e : ℝ) (f : Point → Point)
    (z : Point) : Point :=
  shear σ₀ σ₁ (-(1 - θ z.2) * e) (f z)

/-- The two coordinate derivatives of the time-dependent shear give its
literal area density. The original cap may have arbitrary first derivatives. -/
theorem areaDensity_endpointCapShear {σ₀ σ₁ θ : ℝ → ℝ} {e : ℝ}
    {f : Point → Point} (h₀ : Differentiable ℝ σ₀)
    (h₁ : Differentiable ℝ σ₁) (hθ : Differentiable ℝ θ)
    (hf : Differentiable ℝ f) (z : Point) :
    areaDensity (endpointCapShear σ₀ σ₁ θ e f) z = areaDensity f z +
      e * deriv θ z.2 * (σ₁ (f z).1 - σ₀ (f z).1) *
        (fderiv ℝ f z (1, 0)).1 := by
  let X : Point → ℝ := fun w ↦ (f w).1
  let Y : Point → ℝ := fun w ↦ (f w).2
  let a : Point → ℝ := fun w ↦ -(1 - θ w.2) * e
  let d : Point → ℝ := fun w ↦ σ₁ (X w) - σ₀ (X w)
  have hX : DifferentiableAt ℝ X z := (hf z).fst
  have hY : DifferentiableAt ℝ Y z := (hf z).snd
  have ha : HasFDerivAt a
      ((e * deriv θ z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := ((((hθ z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd).const_sub 1).neg).mul_const e
    convert! (transparency := .all) (postTransparency := .all) h using 1
    ext <;> simp [ContinuousLinearMap.comp_apply]
  have hd : HasFDerivAt d
      ((deriv σ₁ (X z) - deriv σ₀ (X z)) • fderiv ℝ X z) z := by
    have h := ((h₁ (X z)).hasDerivAt.hasFDerivAt.comp z hX.hasFDerivAt).sub
      ((h₀ (X z)).hasDerivAt.hasFDerivAt.comp z hX.hasFDerivAt)
    convert! (transparency := .all) (postTransparency := .all) h using 1
    ext <;> simp [ContinuousLinearMap.comp_apply] <;> ring
  have hshear : HasFDerivAt (endpointCapShear σ₀ σ₁ θ e f)
      ((fderiv ℝ X z).prod
        (fderiv ℝ Y z + a z • fderiv ℝ d z + d z • fderiv ℝ a z)) z := by
    change HasFDerivAt (fun w : Point ↦ (X w, Y w + a w * d w)) _ z
    convert! (transparency := .all) (postTransparency := .all)
      hX.hasFDerivAt.prodMk (hY.hasFDerivAt.add
        (ha.differentiableAt.hasFDerivAt.mul hd.differentiableAt.hasFDerivAt)) using 1
    ext <;> simp [add_assoc]
  have hXeq (v : Point) : fderiv ℝ X z v = (fderiv ℝ f z v).1 := by
    rw [hX.hasFDerivAt.fderiv]
    exact congrArg (fun L : Point →L[ℝ] ℝ ↦ L v) ((hf z).hasFDerivAt.fst.fderiv)
  have hYeq (v : Point) : fderiv ℝ Y z v = (fderiv ℝ f z v).2 := by
    exact congrArg (fun L : Point →L[ℝ] ℝ ↦ L v) ((hf z).hasFDerivAt.snd.fderiv)
  rw [areaDensity, hshear.fderiv, ha.fderiv, hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul,
    hXeq, hYeq]
  change (fderiv ℝ f z (1, 0)).1 *
      ((fderiv ℝ f z (0, 1)).2 + a z *
        ((deriv σ₁ (X z) - deriv σ₀ (X z)) * (fderiv ℝ f z (0, 1)).1) +
        d z * (e * deriv θ z.2 * 1)) -
    ((fderiv ℝ f z (1, 0)).2 + a z *
        ((deriv σ₁ (X z) - deriv σ₀ (X z)) * (fderiv ℝ f z (1, 0)).1) +
        d z * (e * deriv θ z.2 * 0)) * (fderiv ℝ f z (0, 1)).1 = _
  dsimp only [d, X]
  rw [areaDensity]
  ring

end JainFirst.Floer.PlanarGraphContinuation
