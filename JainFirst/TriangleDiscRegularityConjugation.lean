module

public import JainFirst.DiscSplit
-- Reuse the Fredholm transfer and the injectivity of continuous representatives.
import all JainFirst.DiscSplit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Module
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Conjugating the disc Cauchy–Riemann operator by a holomorphic frame change

Let `φ` be entire and let `A + φ(w) B : E → F` be a family of complex-linear maps with
inverse `A' + φ(w) B'`. Multiplication by this frame is a bounded real-linear isomorphism of
the disc Sobolev spaces `W^{1,q}` and of `Lᵠ`. Since the frame is holomorphic, it commutes with
the weak Cauchy–Riemann operator. If, at every point `z` of the circle, the frame carries the
real plane `Λ z` onto `Λ' z`, the two boundary operators are conjugate, so the Fredholm property,
the index and surjectivity transfer.

Multiplication by `A + ψ₁ B₁ + ψ₂ B₂` with smooth real `ψᵢ` is handled by the Leibniz rule for
weak derivatives. For the holomorphic frame, `ψ₁ + iψ₂ = φ`; the correction terms of the Leibniz
rule cancel in the conjugate Wirtinger part by the Cauchy–Riemann equations for `φ`.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal ContDiff

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

section Coefficients

private theorem memLp_top_of_continuous {G : Type*} [NormedAddCommGroup G] {f : ℂ → G}
    (hf : Continuous f) : MemLp f ∞ discMeasure :=
  hf.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
    disc.isOpen.measurableSet ball_subset_closedBall ∞

/-- The essentially bounded coefficient given by a continuous function on the plane. -/
private def continuousCoeff {G : Type*} [NormedAddCommGroup G] (f : ℂ → G)
    (hf : Continuous f) : DiscLp G ∞ :=
  (memLp_top_of_continuous hf).toLp f

private theorem continuousCoeff_ae {G : Type*} [NormedAddCommGroup G] (f : ℂ → G)
    (hf : Continuous f) : continuousCoeff f hf =ᵐ[discMeasure] f :=
  MemLp.coeFn_toLp _

end Coefficients

section SmoothMultiplier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The data of a smooth multiplier `A + ψ₁ B₁ + ψ₂ B₂` with real smooth `ψᵢ`. -/
structure TriangleSmoothFrame (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The constant term. -/
  A : E →L[ℝ] F
  /-- The first variable term. -/
  B₁ : E →L[ℝ] F
  /-- The second variable term. -/
  B₂ : E →L[ℝ] F
  /-- The first smooth coefficient. -/
  ψ₁ : ℂ → ℝ
  /-- The second smooth coefficient. -/
  ψ₂ : ℂ → ℝ
  /-- The first coefficient is smooth. -/
  contDiff_ψ₁ : ContDiff ℝ ∞ ψ₁
  /-- The second coefficient is smooth. -/
  contDiff_ψ₂ : ContDiff ℝ ∞ ψ₂

namespace TriangleSmoothFrame

variable (M : TriangleSmoothFrame E F)

/-- The frame at a point of the plane. -/
def toFun (x : ℂ) : E →L[ℝ] F := M.A + M.ψ₁ x • M.B₁ + M.ψ₂ x • M.B₂

omit [CompleteSpace E] [CompleteSpace F] in
/-- The frame depends continuously on the point. -/
theorem continuous_toFun : Continuous M.toFun :=
  (continuous_const.add (M.contDiff_ψ₁.continuous.smul continuous_const)).add
    (M.contDiff_ψ₂.continuous.smul continuous_const)

set_option backward.isDefEq.respectTransparency true in
omit [CompleteSpace F] in
private theorem continuous_smulRightL_fderiv {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous fun x ↦ ContinuousLinearMap.smulRightL ℝ ℂ F (fderiv ℝ ψ x) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ F).continuous.comp (hψ.continuous_fderiv (by simp))

/-- The zeroth-order part of the derivative of the product. -/
private def correction (x : ℂ) : E →L[ℝ] ℂ →L[ℝ] F :=
  (ContinuousLinearMap.smulRightL ℝ ℂ F (fderiv ℝ M.ψ₁ x)).comp M.B₁ +
    (ContinuousLinearMap.smulRightL ℝ ℂ F (fderiv ℝ M.ψ₂ x)).comp M.B₂

omit [CompleteSpace E] [CompleteSpace F] in
private theorem continuous_correction : Continuous M.correction :=
  ((continuous_smulRightL_fderiv M.contDiff_ψ₁).clm_comp continuous_const).add
    ((continuous_smulRightL_fderiv M.contDiff_ψ₂).clm_comp continuous_const)

/-- The first-order coefficient of the derivative of the product. -/
private def derivCoeff (x : ℂ) : (ℂ →L[ℝ] E) →L[ℝ] ℂ →L[ℝ] F :=
  ContinuousLinearMap.compL ℝ ℂ E F (M.toFun x)

set_option backward.isDefEq.respectTransparency true in
omit [CompleteSpace E] [CompleteSpace F] in
private theorem continuous_derivCoeff : Continuous M.derivCoeff :=
  (ContinuousLinearMap.compL ℝ ℂ E F).continuous.comp M.continuous_toFun

private def valueMulL : DiscW1p E q →L[ℝ] DiscLp F q :=
  (Lp.operatorMultiplication (q : ℝ≥0∞) (continuousCoeff M.toFun M.continuous_toFun)).comp
    valueL

private def derivMulL : DiscW1p E q →L[ℝ] DiscLp (ℂ →L[ℝ] F) q :=
  (Lp.operatorMultiplication (q : ℝ≥0∞)
      (continuousCoeff M.derivCoeff M.continuous_derivCoeff)).comp derivativeL +
    (Lp.operatorMultiplication (q : ℝ≥0∞)
      (continuousCoeff M.correction M.continuous_correction)).comp valueL

omit [CompleteSpace F] in
private theorem valueMulL_ae (u : DiscW1p E q) :
    M.valueMulL (q := q) u =ᵐ[discMeasure] fun x ↦ M.toFun x (valueL u x) := by
  filter_upwards [Lp.operatorMultiplication_ae (continuousCoeff M.toFun M.continuous_toFun)
      (valueL u), continuousCoeff_ae M.toFun M.continuous_toFun] with x h₁ h₂
  change Lp.operatorMultiplication (q : ℝ≥0∞) (continuousCoeff M.toFun M.continuous_toFun)
    (valueL u) x = _
  rw [h₁, h₂]

/-- The Leibniz derivative of the product. -/
def leibnizDeriv (u : DiscW1p E q) (x : ℂ) : ℂ →L[ℝ] F :=
  M.A.comp (derivativeL u x) + (M.ψ₁ x • M.B₁.comp (derivativeL u x) +
      (fderiv ℝ M.ψ₁ x).smulRight (M.B₁ (valueL u x))) +
    (M.ψ₂ x • M.B₂.comp (derivativeL u x) + (fderiv ℝ M.ψ₂ x).smulRight (M.B₂ (valueL u x)))

omit [CompleteSpace F] in
private theorem derivMulL_ae (u : DiscW1p E q) :
    M.derivMulL (q := q) u =ᵐ[discMeasure] M.leibnizDeriv u := by
  filter_upwards [Lp.coeFn_add
      (Lp.operatorMultiplication (q : ℝ≥0∞) (continuousCoeff M.derivCoeff M.continuous_derivCoeff)
        (derivativeL u))
      (Lp.operatorMultiplication (q : ℝ≥0∞) (continuousCoeff M.correction M.continuous_correction)
        (valueL u)),
    Lp.operatorMultiplication_ae (continuousCoeff M.derivCoeff M.continuous_derivCoeff)
      (derivativeL u),
    Lp.operatorMultiplication_ae (continuousCoeff M.correction M.continuous_correction)
      (valueL u),
    continuousCoeff_ae M.derivCoeff M.continuous_derivCoeff,
    continuousCoeff_ae M.correction M.continuous_correction] with x h₀ h₁ h₂ h₃ h₄
  change (Lp.operatorMultiplication (q : ℝ≥0∞)
      (continuousCoeff M.derivCoeff M.continuous_derivCoeff)
      (derivativeL u) + Lp.operatorMultiplication (q : ℝ≥0∞)
        (continuousCoeff M.correction M.continuous_correction) (valueL u) :
      DiscLp (ℂ →L[ℝ] F) q) x = _
  rw [h₀, Pi.add_apply, h₁, h₂, h₃, h₄]
  ext v
  simp only [leibnizDeriv, correction, derivCoeff, toFun, ContinuousLinearMap.compL_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  abel

private theorem hasWeakFDerivOn_leibniz (u : DiscW1p E q) :
    HasWeakFDerivOn volume disc (fun x ↦ M.toFun x (valueL u x)) (M.leibnizDeriv u) := by
  have hu := hasWeakFDerivOn u
  have h := (hu.clm_comp M.A).add (((hu.clm_comp M.B₁).contDiff_smul M.contDiff_ψ₁).add
    ((hu.clm_comp M.B₂).contDiff_smul M.contDiff_ψ₂))
  have he : (fun x ↦ M.toFun x (valueL u x)) =
      (fun x ↦ M.A (valueL u x)) + ((fun x ↦ M.ψ₁ x • M.B₁ (valueL u x)) +
        (fun x ↦ M.ψ₂ x • M.B₂ (valueL u x))) := by
    funext x
    simp only [toFun, add_apply, smul_apply,
      Pi.add_apply, add_assoc]
  have hd : M.leibnizDeriv u = (fun x ↦ M.A.comp (derivativeL u x)) +
      ((fun x ↦ M.ψ₁ x • M.B₁.comp (derivativeL u x) +
        (fderiv ℝ M.ψ₁ x).smulRight (M.B₁ (valueL u x))) +
      (fun x ↦ M.ψ₂ x • M.B₂.comp (derivativeL u x) +
        (fderiv ℝ M.ψ₂ x).smulRight (M.B₂ (valueL u x)))) := by
    funext x
    simp only [leibnizDeriv, Pi.add_apply, add_assoc]
  rw [he, hd]
  exact h

/-- Multiplication of disc Sobolev fields by the smooth frame. -/
def mulW1pL : DiscW1p E q →L[ℝ] DiscW1p F q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F q) (DiscLp (ℂ →L[ℝ] F) q)
  refine ((e.symm : _ →L[ℝ] _).comp ((M.valueMulL).prod (M.derivMulL))).codRestrict
    _ fun u ↦ ?_
  have hw : HasWeakFDerivOn volume disc (M.valueMulL u) (M.derivMulL u) :=
    ((M.hasWeakFDerivOn_leibniz u).congr_ae (M.valueMulL_ae u).symm).congr_ae_deriv
      (M.derivMulL_ae u).symm
  apply (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn (mu := volume) (Omega := disc)
    (ContinuousLinearMap.id ℝ (DiscLp F q)) _).2
  simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply] using hw

private theorem valueL_mulW1pL (u : DiscW1p E q) :
    valueL (M.mulW1pL u) = M.valueMulL u := by
  rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
  simp only [mulW1pL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst]

/-- The value of the product is the pointwise product with the frame. -/
theorem valueL_mulW1pL_ae (u : DiscW1p E q) :
    valueL (M.mulW1pL u) =ᵐ[discMeasure] fun x ↦ M.toFun x (valueL u x) := by
  rw [valueL_mulW1pL]
  exact M.valueMulL_ae u

/-- The product has the Leibniz weak derivative. -/
theorem hasWeakFDerivOn_valueL_mulW1pL (u : DiscW1p E q) :
    HasWeakFDerivOn volume disc (valueL (M.mulW1pL u)) (M.leibnizDeriv u) :=
  (M.hasWeakFDerivOn_leibniz u).congr_ae (M.valueL_mulW1pL_ae u).symm

/-- On the closed disc the continuous representative is multiplied pointwise by the frame. -/
theorem representative_mulW1pL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hq : 2 < q)
    (u : DiscW1p E q) (z : closedBall (0 : ℂ) 1) :
    representativeL hq (M.mulW1pL u) z = M.toFun z (representativeL hq u z) := by
  obtain ⟨v, hv, huv, hrep⟩ := exists_continuousOn_representative hq u
  have hae : valueL (M.mulW1pL u) =ᵐ[discMeasure] fun x ↦ M.toFun x (v x) :=
    (M.valueL_mulW1pL_ae u).trans (huv.mono fun x h ↦ by simp only [h])
  rw [representativeL_eq_of_ae_eq hq _ (M.continuous_toFun.continuousOn.clm_apply hv) hae, hrep]

end TriangleSmoothFrame

end SmoothMultiplier

section HolomorphicFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]
  (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
private theorem smul_eq_re_add_im (c : ℂ) (x : F) : c • x = c.re • x + c.im • (I • x) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- The holomorphic frame `A + φ B`, written as `A + (re φ) B + (im φ) (i B)`. -/
def triangleHoloFrame (A B : E →L[ℂ] F) : TriangleSmoothFrame E F where
  A := A.restrictScalars ℝ
  B₁ := B.restrictScalars ℝ
  B₂ := (I • B).restrictScalars ℝ
  ψ₁ x := (φ x).re
  ψ₂ x := (φ x).im
  contDiff_ψ₁ := reCLM.contDiff.comp (hφ.contDiff.restrict_scalars ℝ)
  contDiff_ψ₂ := imCLM.contDiff.comp (hφ.contDiff.restrict_scalars ℝ)

omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
@[simp]
theorem triangleHoloFrame_toFun_apply (A B : E →L[ℂ] F) (x : ℂ) (e : E) :
    (triangleHoloFrame φ hφ A B).toFun x e = (A + φ x • B) e := by
  simp only [TriangleSmoothFrame.toFun, triangleHoloFrame, add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [smul_eq_re_add_im (φ x) (B e), add_assoc]

include hφ in
omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
private theorem fderiv_re_apply (x v : ℂ) :
    fderiv ℝ (fun y ↦ (φ y).re) x v = (v * deriv φ x).re := by
  have h : HasFDerivAt (fun y ↦ (φ y).re)
      (reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ x)).restrictScalars ℝ))
      x :=
    reCLM.hasFDerivAt.comp x ((hφ x).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [smul_eq_mul]

include hφ in
omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
private theorem fderiv_im_apply (x v : ℂ) :
    fderiv ℝ (fun y ↦ (φ y).im) x v = (v * deriv φ x).im := by
  have h : HasFDerivAt (fun y ↦ (φ y).im)
      (imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ x)).restrictScalars ℝ))
      x :=
    imCLM.hasFDerivAt.comp x ((hφ x).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [smul_eq_mul]

/-- Multiplication by the holomorphic frame on `Lᵠ`. -/
def triangleHoloLpL (A B : E →L[ℂ] F) : DiscLp E q →L[ℝ] DiscLp F q :=
  Lp.operatorMultiplication (q : ℝ≥0∞)
    (continuousCoeff (triangleHoloFrame φ hφ A B).toFun
      (triangleHoloFrame φ hφ A B).continuous_toFun)

omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem triangleHoloLpL_ae (A B : E →L[ℂ] F) (f : DiscLp E q) :
    triangleHoloLpL (q := q) φ hφ A B f =ᵐ[discMeasure] fun x ↦ (A + φ x • B) (f x) := by
  filter_upwards [Lp.operatorMultiplication_ae (continuousCoeff
      (triangleHoloFrame φ hφ A B).toFun (triangleHoloFrame φ hφ A B).continuous_toFun) f,
    continuousCoeff_ae (triangleHoloFrame φ hφ A B).toFun
      (triangleHoloFrame φ hφ A B).continuous_toFun] with x h₁ h₂
  change Lp.operatorMultiplication (q : ℝ≥0∞) (continuousCoeff
    (triangleHoloFrame φ hφ A B).toFun (triangleHoloFrame φ hφ A B).continuous_toFun) f x = _
  rw [h₁, h₂, triangleHoloFrame_toFun_apply]

omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The pointwise cancellation behind the commutation: the Leibniz correction terms of a
holomorphic factor have no conjugate Wirtinger part. -/
private theorem holo_conjWirtinger_algebra (A B : E →L[ℂ] F) (c d : ℂ) (D : ℂ →L[ℝ] E)
    (e : E) :
    (2 : ℂ)⁻¹ • ((A (D 1) + (c.re • B (D 1) + (1 * d).re • B e) +
        (c.im • (I • B (D 1)) + (1 * d).im • (I • B e))) +
      I • (A (D I) + (c.re • B (D I) + (I * d).re • B e) +
        (c.im • (I • B (D I)) + (I * d).im • (I • B e)))) =
      (A + c • B) ((2 : ℂ)⁻¹ • (D 1 + I • D I)) := by
  simp only [add_apply, smul_apply, map_add, map_smul, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, neg_smul,
    ← Complex.coe_smul]
  rw [smul_eq_re_add_im c]
  simp only [← Complex.coe_smul, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf
  linear_combination (I / 2) * Complex.re_add_im c - ((c.im : ℂ) / 2) * Complex.I_sq

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- **The holomorphic frame commutes with `∂̄`.** -/
theorem dbarL_mulW1pL_triangleHoloFrame (A B : E →L[ℂ] F) (u : DiscW1p E q) :
    dbarL ((triangleHoloFrame φ hφ A B).mulW1pL u) =
      triangleHoloLpL φ hφ A B (dbarL u) := by
  have h₁ := ((triangleHoloFrame φ hφ A B).hasWeakFDerivOn_valueL_mulW1pL
    u).hasWeakConjWirtingerDerivOn
  have hS := (hasWeakConjWirtingerDerivOn ((triangleHoloFrame φ hφ A B).mulW1pL u)).ae_eq h₁
  have hu := (hasWeakConjWirtingerDerivOn u).ae_eq (hasWeakFDerivOn u).hasWeakConjWirtingerDerivOn
  apply Lp.ext
  filter_upwards [hS, hu, triangleHoloLpL_ae φ hφ A B (dbarL u)] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₃, hx₂, ← holo_conjWirtinger_algebra A B (φ x) (deriv φ x) (derivativeL u x)
    (valueL u x)]
  simp only [TriangleSmoothFrame.leibnizDeriv, triangleHoloFrame, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_restrictScalars', fderiv_re_apply φ hφ, fderiv_im_apply φ hφ]

omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
private theorem holo_inverse_apply (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (x : ℂ) (v : E) : (A' + φ x • B') ((A + φ x • B) v) = v := by
  rw [← ContinuousLinearMap.comp_apply, hinv x, ContinuousLinearMap.id_apply]

/-- The holomorphic frame as a real-linear isomorphism of `Lᵠ` fields. -/
def triangleHoloLpEquiv (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F) :
    DiscLp E q ≃L[ℝ] DiscLp F q :=
  ContinuousLinearEquiv.equivOfInverse (triangleHoloLpL φ hφ A B) (triangleHoloLpL φ hφ A' B')
    (fun f ↦ Lp.ext <| by
      filter_upwards [triangleHoloLpL_ae φ hφ A' B' (triangleHoloLpL φ hφ A B f),
        triangleHoloLpL_ae φ hφ A B f] with x h₁ h₂
      rw [h₁, h₂, holo_inverse_apply φ A B A' B' hinv])
    (fun f ↦ Lp.ext <| by
      filter_upwards [triangleHoloLpL_ae φ hφ A B (triangleHoloLpL φ hφ A' B' f),
        triangleHoloLpL_ae φ hφ A' B' f] with x h₁ h₂
      rw [h₁, h₂, holo_inverse_apply φ A' B' A B hinv'])

omit [CompleteSpace E] [FiniteDimensional ℂ E] [CompleteSpace F] [FiniteDimensional ℂ F] in
@[simp]
theorem triangleHoloLpEquiv_apply (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (f : DiscLp E q) :
    triangleHoloLpEquiv φ hφ A B A' B' hinv hinv' f = triangleHoloLpL φ hφ A B f := by
  unfold triangleHoloLpEquiv
  rfl

variable (hq : 2 < q)

private def holoBoundaryL (A B : E →L[ℂ] F) (Λ : Circle → Submodule ℝ E)
    (Λ' : Circle → Submodule ℝ F) (h : ∀ (z : Circle) (v : E), v ∈ Λ z → (A + φ z • B) v ∈ Λ' z) :
    boundarySubmodule hq id Λ →L[ℝ] boundarySubmodule hq id Λ' :=
  (((triangleHoloFrame φ hφ A B).mulW1pL).comp (boundarySubmodule hq id Λ).subtypeL).codRestrict
    _ fun u ↦ by
      apply (mem_boundarySubmodule hq id Λ').2
      intro z
      change representativeL hq ((triangleHoloFrame φ hφ A B).mulW1pL u.1)
        (circleInclusion z) ∈ Λ' z
      rw [TriangleSmoothFrame.representative_mulW1pL, triangleHoloFrame_toFun_apply]
      exact h z _ ((mem_boundarySubmodule hq id Λ).1 u.2 z)

private theorem holoBoundaryL_coe (A B : E →L[ℂ] F) (Λ : Circle → Submodule ℝ E)
    (Λ' : Circle → Submodule ℝ F) (h : ∀ (z : Circle) (v : E), v ∈ Λ z → (A + φ z • B) v ∈ Λ' z)
    (u : boundarySubmodule hq id Λ) :
    (holoBoundaryL φ hφ hq A B Λ Λ' h u : DiscW1p F q) =
      (triangleHoloFrame φ hφ A B).mulW1pL u.1 :=
  rfl

/-- The holomorphic frame as an isomorphism of the Sobolev spaces with boundary conditions. -/
def triangleHoloBoundaryEquiv (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (Λ : Circle → Submodule ℝ E) (Λ' : Circle → Submodule ℝ F)
    (hΛ : ∀ (z : Circle) (v : E), v ∈ Λ z ↔ (A + φ z • B) v ∈ Λ' z) :
    boundarySubmodule hq id Λ ≃L[ℝ] boundarySubmodule hq id Λ' :=
  ContinuousLinearEquiv.equivOfInverse
    (holoBoundaryL φ hφ hq A B Λ Λ' fun z v hv ↦ (hΛ z v).1 hv)
    (holoBoundaryL φ hφ hq A' B' Λ' Λ fun z v hv ↦ (hΛ z _).2 (by
      rwa [holo_inverse_apply φ A' B' A B hinv' z v]))
    (fun u ↦ Subtype.ext <| representativeL_injective hq <| ContinuousMap.ext fun w ↦ by
      rw [holoBoundaryL_coe, holoBoundaryL_coe, TriangleSmoothFrame.representative_mulW1pL,
        TriangleSmoothFrame.representative_mulW1pL, triangleHoloFrame_toFun_apply,
        triangleHoloFrame_toFun_apply, holo_inverse_apply φ A B A' B' hinv])
    (fun u ↦ Subtype.ext <| representativeL_injective hq <| ContinuousMap.ext fun w ↦ by
      rw [holoBoundaryL_coe, holoBoundaryL_coe, TriangleSmoothFrame.representative_mulW1pL,
        TriangleSmoothFrame.representative_mulW1pL, triangleHoloFrame_toFun_apply,
        triangleHoloFrame_toFun_apply, holo_inverse_apply φ A' B' A B hinv'])

/-- The underlying Sobolev field of the image is the product with the frame. -/
theorem triangleHoloBoundaryEquiv_coe (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (Λ : Circle → Submodule ℝ E) (Λ' : Circle → Submodule ℝ F)
    (hΛ : ∀ (z : Circle) (v : E), v ∈ Λ z ↔ (A + φ z • B) v ∈ Λ' z)
    (u : boundarySubmodule hq id Λ) :
    (triangleHoloBoundaryEquiv φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ u : DiscW1p F q) =
      (triangleHoloFrame φ hφ A B).mulW1pL u.1 := by
  unfold triangleHoloBoundaryEquiv
  rfl

/-- **Conjugation.** The holomorphic frame intertwines the two boundary operators. -/
theorem triangleHolo_conj_boundaryDbarL (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (Λ : Circle → Submodule ℝ E) (Λ' : Circle → Submodule ℝ F)
    (hΛ : ∀ (z : Circle) (v : E), v ∈ Λ z ↔ (A + φ z • B) v ∈ Λ' z) :
    (triangleHoloLpEquiv (q := q) φ hφ A B A' B' hinv hinv').toContinuousLinearMap.comp
        (boundaryDbarL hq id Λ) =
      (boundaryDbarL hq id Λ').comp
        (triangleHoloBoundaryEquiv φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change triangleHoloLpL φ hφ A B (dbarL u.1) =
    dbarL ((triangleHoloBoundaryEquiv φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ u : DiscW1p F q))
  rw [triangleHoloBoundaryEquiv_coe, dbarL_mulW1pL_triangleHoloFrame]

include hφ in
set_option synthInstance.maxHeartbeats 100000 in
/-- A boundary operator conjugate to a Fredholm one by a holomorphic frame is Fredholm, with the
same index. -/
theorem boundaryDbarL_isFredholm_index_of_triangleHolo (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (Λ : Circle → Submodule ℝ E) (Λ' : Circle → Submodule ℝ F)
    (hΛ : ∀ (z : Circle) (v : E), v ∈ Λ z ↔ (A + φ z • B) v ∈ Λ' z)
    (h : (boundaryDbarL hq id Λ').IsFredholm) :
    (boundaryDbarL hq id Λ).IsFredholm ∧
      (boundaryDbarL hq id Λ).index = (boundaryDbarL hq id Λ').index :=
  fredholm_index_of_equiv (triangleHoloBoundaryEquiv φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ)
    (triangleHoloLpEquiv φ hφ A B A' B' hinv hinv')
    (triangleHolo_conj_boundaryDbarL φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ) h

include hφ in
/-- A boundary operator conjugate to a surjective one by a holomorphic frame is surjective. -/
theorem boundaryDbarL_surjective_of_triangleHolo (A B : E →L[ℂ] F) (A' B' : F →L[ℂ] E)
    (hinv : ∀ x, (A' + φ x • B').comp (A + φ x • B) = ContinuousLinearMap.id ℂ E)
    (hinv' : ∀ x, (A + φ x • B).comp (A' + φ x • B') = ContinuousLinearMap.id ℂ F)
    (Λ : Circle → Submodule ℝ E) (Λ' : Circle → Submodule ℝ F)
    (hΛ : ∀ (z : Circle) (v : E), v ∈ Λ z ↔ (A + φ z • B) v ∈ Λ' z)
    (h : Function.Surjective (boundaryDbarL hq id Λ')) :
    Function.Surjective (boundaryDbarL hq id Λ) := by
  let e := triangleHoloBoundaryEquiv φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ
  let e' := triangleHoloLpEquiv (q := q) φ hφ A B A' B' hinv hinv'
  intro f
  obtain ⟨v, hv⟩ := h (e' f)
  refine ⟨e.symm v, e'.injective ?_⟩
  have hc : e' (boundaryDbarL hq id Λ (e.symm v)) = boundaryDbarL hq id Λ' (e (e.symm v)) :=
    DFunLike.congr_fun
      (triangleHolo_conj_boundaryDbarL φ hφ hq A B A' B' hinv hinv' Λ Λ' hΛ) (e.symm v)
  rw [hc, e.apply_symm_apply, hv]

end HolomorphicFrame

end JainFirst.DiscSobolev
