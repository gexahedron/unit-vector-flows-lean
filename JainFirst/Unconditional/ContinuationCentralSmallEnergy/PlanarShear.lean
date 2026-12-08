module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingGraph
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual vertical shear of the retained comparison preserves the
planar area form, in the literal physical complex-plane coordinates. -/
@[expose] public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open JainFirst.Pairwise

set_option autoImplicit false

theorem cylindrical_shear_fderiv_re_im (C H r : ℝ) (z v : ℂ) :
    let d := deriv (fun x ↦ cylindricalTestIncomingProfile C H x -
      cylindricalTestOutgoingProfile C H x) z.re
    ((fderiv ℝ (cylindricalTestComplexShear C H r) z v).re,
      (fderiv ℝ (cylindricalTestComplexShear C H r) z v).im) =
        (v.re, v.im + r * (d * v.re)) := by
  let f : ℝ → ℝ := fun x ↦ cylindricalTestIncomingProfile C H x -
    cylindricalTestOutgoingProfile C H x
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_cylindricalTestProfile H (-C - 2)).sub (contDiff_cylindricalTestProfile H (C + 1))
  have hd := (hf.differentiable (by simp) z.re).hasDerivAt
  have h₁ := (hd.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).const_mul r
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp z h₁).mul_const Complex.I
  have h₃ := (hasFDerivAt_id (𝕜 := ℝ) z).add h₂
  have he : (fun y : ℂ ↦ y + ((r * f y.re : ℝ) : ℂ) * Complex.I) =
      cylindricalTestComplexShear C H r := by
    funext y
    apply Complex.ext <;> simp [f, cylindricalTestComplexShear, Complex.mul_re, Complex.mul_im]
  change _ = (v.re, v.im + r * (deriv f z.re * v.re))
  have he' : (id + fun y : ℂ ↦ (⇑Complex.ofRealCLM ∘ fun w : ℂ ↦ r * (f ∘ Complex.re) w) y * Complex.I) =
      cylindricalTestComplexShear C H r := he
  have hD := h₃.fderiv
  rw [he'] at hD
  rw [hD]
  simp [ContinuousLinearMap.comp_apply, Complex.mul_re, Complex.mul_im, smul_eq_mul, mul_comm]

theorem cylindrical_shear_preserves_planar_area (C H r : ℝ) (z v w : ℂ) :
    (fderiv ℝ (cylindricalTestComplexShear C H r) z v).re *
        (fderiv ℝ (cylindricalTestComplexShear C H r) z w).im -
      (fderiv ℝ (cylindricalTestComplexShear C H r) z v).im *
        (fderiv ℝ (cylindricalTestComplexShear C H r) z w).re =
      v.re * w.im - v.im * w.re := by
  have hv := cylindrical_shear_fderiv_re_im C H r z v
  have hw := cylindrical_shear_fderiv_re_im C H r z w
  dsimp at hv hw
  rw [(Prod.mk.inj hv).1, (Prod.mk.inj hv).2, (Prod.mk.inj hw).1, (Prod.mk.inj hw).2]
  ring

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.cylindrical_shear_preserves_planar_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.cylindrical_shear_preserves_planar_area
