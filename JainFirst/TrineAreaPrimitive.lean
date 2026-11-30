module

public import JainFirst.RoundAreaNormalization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases

/-! # A primitive for the round trine disc area form -/

public noncomputable section

open Complex TauCeti
open scoped ContDiff Manifold

namespace JainFirst

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private def primitiveCoefficient (z : ℂ) : ℝ := 4 / (3 + normSq z)

private theorem primitiveDenominator_ne_zero (z : ℂ) : (3 + normSq z : ℝ) ≠ 0 :=
  (show 0 < 3 + normSq z by linarith [normSq_nonneg z]).ne'

private def roughTrineAreaPrimitive : RoughForm Iℝ ℂ ℝ 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0
    (primitiveCoefficient z • (z.re • imCLM - z.im • reCLM))

private theorem roughTrineAreaPrimitive_contDiff :
    ContDiff ℝ ∞ (E := ℂ) (F := ℂ [⋀^Fin 1]→L[ℝ] ℝ) roughTrineAreaPrimitive := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re) := reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ ↦ z.im) := imCLM.contDiff
  have hnorm : ContDiff ℝ ∞ normSq := by
    rw [show (normSq : ℂ → ℝ) = (fun z ↦ z.re * z.re + z.im * z.im) from funext normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hcoefficient : ContDiff ℝ ∞ primitiveCoefficient :=
    contDiff_const.div (contDiff_const.add hnorm) primitiveDenominator_ne_zero
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hcoefficient.smul ((hre.smul contDiff_const).sub (him.smul contDiff_const)))

/-- The smooth one-form `4 / (3 + |z|²) • (x dy - y dx)` on the complex plane. -/
def trineAreaPrimitive : SmoothForm Iℝ ℂ ℝ 1 :=
  ⟨roughTrineAreaPrimitive,
    (isSmoothForm_modelSpace_iff.mpr roughTrineAreaPrimitive_contDiff).mem_smoothBundleForms⟩

/-- Evaluation of the primitive in affine coordinates. -/
theorem trineAreaPrimitive_apply (z v : ℂ) :
    trineAreaPrimitive.val z ![v] = 4 / (3 + normSq z) * (z.re * v.im - z.im * v.re) := by
  change ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    (primitiveCoefficient z • (z.re • imCLM - z.im • reCLM)) (![v] : Fin 1 → ℂ) = _
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

private theorem fderiv_trineAreaPrimitive_apply (z u v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ trineAreaPrimitive.val w ![v]) z u =
      (-8 * (z.re * u.re + z.im * u.im) * (z.re * v.im - z.im * v.re) /
          (3 + normSq z) ^ 2 + 4 * (u.re * v.im - u.im * v.re) / (3 + normSq z)) := by
  let l (t : ℝ) := z + t • u
  have hl : HasDerivAt l u 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hre : HasDerivAt (fun t ↦ (l t).re) u.re 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt 0 hl
  have him : HasDerivAt (fun t ↦ (l t).im) u.im 0 :=
    imCLM.hasFDerivAt.comp_hasDerivAt 0 hl
  have hnorm : HasDerivAt (fun t ↦ normSq (l t)) (2 * (z.re * u.re + z.im * u.im)) 0 := by
    convert (hre.pow 2).add (him.pow 2) using 1
    · funext t
      simp only [normSq_apply, pow_two, Pi.add_apply, Pi.mul_apply]
    · simp [l]
      ring
  have hden := hnorm.const_add 3
  have hnum := ((hre.mul_const v.im).sub (him.mul_const v.re)).const_mul 4
  have hd := hnum.fun_div hden (primitiveDenominator_ne_zero (l 0))
  have hdiff : Differentiable ℝ (fun w : ℂ ↦ trineAreaPrimitive.val w ![v]) :=
    (roughTrineAreaPrimitive_contDiff.differentiable (by simp)).continuousAlternatingMap_apply_const ![v]
  have h₀ : l 0 = z := by simp [l]
  have hline := (hdiff (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hf : (fun t : ℝ ↦ trineAreaPrimitive.val (l t) ![v]) =
      fun t ↦ 4 * ((l t).re * v.im - (l t).im * v.re) / (3 + normSq (l t)) := by
    funext t
    rw [trineAreaPrimitive_apply, div_mul_eq_mul_div]
  change HasDerivAt (fun t ↦ trineAreaPrimitive.val (l t) ![v]) _ 0 at hline
  rw [hf] at hline
  have he := hline.unique hd
  simp only [Pi.sub_apply, h₀] at he
  rw [he]
  field_simp [primitiveDenominator_ne_zero z]
  ring

/-- The exterior derivative of the primitive has the same oriented density as the
pullback of the trine product form. -/
theorem mextDeriv_trineAreaPrimitive_basis (z : ℂ) :
    mextDeriv trineAreaPrimitive.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] =
      (8 / 3 : ℝ) / (1 + ‖z‖ ^ 2 / 3) ^ 2 := by
  rw [mextDeriv_eq_extDeriv]
  change extDeriv (𝕜 := ℝ) (E := ℂ) (F := ℝ) roughTrineAreaPrimitive z ![1, Complex.I] = _
  rw [extDeriv_apply (roughTrineAreaPrimitive_contDiff.differentiable (by simp) z), Fin.sum_univ_two]
  change _ • fderiv ℝ (fun w ↦ trineAreaPrimitive.val w
      ![Complex.I]) z 1 + _ • fderiv ℝ (fun w ↦ trineAreaPrimitive.val w
      ![((1 : ℂ) : TangentSpace Iℝ w)]) z Complex.I = _
  rw [fderiv_trineAreaPrimitive_apply, fderiv_trineAreaPrimitive_apply, ← Complex.sq_norm]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    one_re, one_im, I_re, I_im, mul_one, mul_zero, zero_add, add_zero, sub_zero, zero_sub]
  have h : (1 + normSq z / 3 : ℝ) ≠ 0 :=
    (show 0 < 1 + normSq z / 3 by linarith [normSq_nonneg z]).ne'
  field_simp [primitiveDenominator_ne_zero z, h]
  rw [Complex.sq_norm, normSq_apply z]
  ring

private theorem complexTwoForms_ext
    {f g : ℂ [⋀^Fin 2]→L[ℝ] ℝ} (h : f ![1, Complex.I] = g ![1, Complex.I]) : f = g := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Complex.basisOneI.ext_alternating
  intro v hv
  have hv' : (fun i ↦ Complex.basisOneI (v i)) =
      ![Complex.basisOneI (v 0), Complex.basisOneI (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change f (fun i ↦ Complex.basisOneI (v i)) = g (fun i ↦ Complex.basisOneI (v i))
  rw [hv']
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hfin (v 0) with hv0 | hv0 <;> rcases hfin (v 1) with hv1 | hv1
  · exact (by decide : (0 : Fin 2) ≠ 1) (hv (hv0.trans hv1.symm)) |>.elim
  · simpa [hv0, hv1, Complex.coe_basisOneI] using h
  · have hf := f.apply_vecCons_swap (1 : ℂ) Complex.I
    have hg := g.apply_vecCons_swap (1 : ℂ) Complex.I
    rw [h] at hf
    simpa [hv0, hv1, Complex.coe_basisOneI] using hf.trans hg.symm
  · exact (by decide : (0 : Fin 2) ≠ 1) (hv (hv0.trans hv1.symm)) |>.elim

/-- The round product form pulls back to the exterior derivative of the explicit primitive. -/
theorem mextDeriv_trineAreaPrimitive :
    mextDeriv trineAreaPrimitive.val = mpullback Iℝ I₃ roundTrineDisc trineProductForm.val := by
  funext z
  apply complexTwoForms_ext
  exact (mextDeriv_trineAreaPrimitive_basis z).trans (roundTrineDisc_areaDensity z).symm

end JainFirst
