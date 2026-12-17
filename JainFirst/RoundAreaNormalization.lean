module

public import JainFirst.TrineDiscArea
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The round area density in affine coordinates

The signed chart density is the scalar triple product of the sphere point
with the two coordinate derivatives. The two nonconstant factors of the
round trine disk give the radial density whose integral is `2π`.
-/

public noncomputable section

open Complex Matrix MeasureTheory Metric TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst

private abbrev affineSphere (z : ℂ) : Fin 3 → ℝ :=
  OnePoint.sphereCoords (z : OnePoint ℂ)

private theorem sphereDenominator_ne_zero (z : ℂ) : (1 + normSq z : ℝ) ≠ 0 :=
  (show 0 < 1 + normSq z by linarith [normSq_nonneg z]).ne'

private def squaredNormDerivative (z v : ℂ) : ℝ := 2 * (z.re * v.re + z.im * v.im)

private abbrev affineNumerator (z : ℂ) : Fin 3 → ℝ :=
  ![2 * z.re, -(2 * z.im), normSq z - 1]

private abbrev affineNumeratorDerivative (z v : ℂ) : Fin 3 → ℝ :=
  ![2 * v.re, -(2 * v.im), squaredNormDerivative z v]

private theorem affineSphere_contDiff : ContDiff ℝ ∞ affineSphere := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hnorm : ContDiff ℝ ∞ normSq := by
    rw [show (normSq : ℂ → ℝ) = (fun z ↦ z.re * z.re + z.im * z.im) from funext normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hden : ContDiff ℝ ∞ (fun z : ℂ => (1 + normSq z)⁻¹) :=
    (contDiff_const.add hnorm).inv sphereDenominator_ne_zero
  have hnum : ContDiff ℝ ∞ affineNumerator := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const.mul hre
    · exact (contDiff_const.mul him).neg
    · exact hnorm.sub contDiff_const
  rw [show affineSphere = (fun z ↦ (1 + normSq z)⁻¹ • affineNumerator z) from
    funext OnePoint.sphereCoords_coe]
  exact hden.smul hnum

private theorem fderiv_affineSphere_apply (z v : ℂ) (i : Fin 3) :
    fderiv ℝ affineSphere z v i =
      (affineNumeratorDerivative z v i * (1 + normSq z) -
        affineNumerator z i * squaredNormDerivative z v) / (1 + normSq z) ^ 2 := by
  let l (t : ℝ) := z + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hr : HasDerivAt (fun t ↦ (l t).re) v.re 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
  have hi : HasDerivAt (fun t ↦ (l t).im) v.im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
  have hnorm : HasDerivAt (fun t ↦ normSq (l t)) (squaredNormDerivative z v) 0 := by
    convert (hr.pow 2).add (hi.pow 2) using 1
    · funext t
      simp only [Complex.normSq_apply, pow_two, Pi.add_apply, Pi.mul_apply]
    · simp [l, squaredNormDerivative]
      ring
  have hden : HasDerivAt (fun t ↦ 1 + normSq (l t)) (squaredNormDerivative z v) 0 :=
    hnorm.const_add 1
  have hnum : HasDerivAt (fun t ↦ affineNumerator (l t) i)
      (affineNumeratorDerivative z v i) 0 := by
    fin_cases i
    · exact hr.const_mul 2
    · exact (hi.const_mul 2).neg
    · exact hnorm.sub_const 1
  have hquot := hnum.fun_div hden (sphereDenominator_ne_zero (l 0))
  have hline : HasDerivAt (fun t ↦ affineSphere (l t) i) (fderiv ℝ affineSphere z v i) 0 := by
    have hd := (affineSphere_contDiff.differentiable (by simp) z).hasFDerivAt
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
      (x := affineSphere (l 0))
    have h : l 0 = z := by simp [l]
    rw [← h] at hd
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      h] using (hp.comp (l 0) hd).comp_hasDerivAt (0 : ℝ) hl
  have hfunc : (fun t ↦ affineSphere (l t) i) =
      fun t ↦ affineNumerator (l t) i / (1 + normSq (l t)) := by
    funext t
    rw [affineSphere, OnePoint.sphereCoords_coe, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfunc] at hline
  simpa only [l, zero_smul, add_zero] using hline.unique hquot

/-- In the actual chart used by the round trine, the oriented sphere area density
is `4 / (1 + ‖z‖²)^2`. -/
theorem affineSphere_tripleProduct (z : ℂ) :
    OnePoint.sphereCoords (z : OnePoint ℂ) ⬝ᵥ
      (fderiv ℝ (fun w : ℂ ↦ OnePoint.sphereCoords (w : OnePoint ℂ)) z 1 ⨯₃
        fderiv ℝ (fun w : ℂ ↦ OnePoint.sphereCoords (w : OnePoint ℂ)) z Complex.I) =
        4 / (1 + normSq z) ^ 2 := by
  change affineSphere z ⬝ᵥ (fderiv ℝ affineSphere z 1 ⨯₃ fderiv ℝ affineSphere z Complex.I) = _
  rw [dotProduct, Fin.sum_univ_three, cross_apply]
  simp [fderiv_affineSphere_apply, affineSphere, OnePoint.sphereCoords_coe,
    affineNumerator, affineNumeratorDerivative, squaredNormDerivative]
  field_simp [sphereDenominator_ne_zero z]
  simp only [Complex.normSq_apply]
  ring

local notation "Iℝ" => 𝓘(ℝ, ℂ)

/-- The finite affine chart of the round sphere used in the trine disc. -/
abbrev roundAffineChart (z : ℂ) : UnitSphere := OnePoint.homeomorphSphere (z : OnePoint ℂ)

private abbrev coordsEquiv : Vec3 ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

private theorem roundAffineChart_coe (z : ℂ) :
    (roundAffineChart z : Vec3) = coordsEquiv.symm (affineSphere z) :=
  OnePoint.coe_homeomorphSphere (z : OnePoint ℂ)

private theorem contMDiff_roundAffineChart : ContMDiff Iℝ (𝓡 2) ∞ roundAffineChart := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have hm (z : ℂ) : coordsEquiv.symm (affineSphere z) ∈ sphere (0 : Vec3) 1 := by
    rw [← roundAffineChart_coe]
    exact (roundAffineChart z).prop
  have hcod : Set.codRestrict (coordsEquiv.symm ∘ affineSphere) (sphere (0 : Vec3) 1) hm =
      roundAffineChart := funext fun z ↦ Subtype.ext (roundAffineChart_coe z).symm
  rw [← hcod]
  exact (coordsEquiv.symm.contDiff.comp affineSphere_contDiff).contMDiff.codRestrict_sphere (n := 2) hm

private theorem mvfderiv_coe_mfderiv_roundAffineChart (z : ℂ) (v : TangentSpace Iℝ z) :
    ofLp (mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (roundAffineChart z)
      (mfderiv Iℝ (𝓡 2) roundAffineChart z v)) = fderiv ℝ affineSphere z v := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have h₁ : mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (roundAffineChart z)
      (mfderiv Iℝ (𝓡 2) roundAffineChart z v) =
      fderiv ℝ (fun w ↦ (roundAffineChart w : Vec3)) z v :=
    (mvfderiv_comp_apply z
      ((contMDiff_coe_sphere (n := 2) (m := 1) (roundAffineChart z)).mdifferentiableAt one_ne_zero)
      ((contMDiff_roundAffineChart z).mdifferentiableAt (by simp)) v).symm.trans
        (mvfderiv_eq_fderiv_apply ..)
  have h₂ : (fun w ↦ (roundAffineChart w : Vec3)) = coordsEquiv.symm ∘ affineSphere :=
    funext roundAffineChart_coe
  have hdiff : fderiv ℝ (fun w ↦ (roundAffineChart w : Vec3)) z =
      coordsEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ affineSphere z) := by
    rw [h₂]
    exact (coordsEquiv.symm.hasFDerivAt.comp z
      (affineSphere_contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
  exact (congrArg coordsEquiv h₁).trans
    ((congrArg (fun d : ℂ →L[ℝ] Vec3 ↦ coordsEquiv (d (show ℂ from v))) hdiff).trans
      (coordsEquiv.apply_symm_apply _))

/-- The outward area form pulls back to the positive affine area density. -/
theorem mpullback_roundAffineChart_sphereAreaForm (z : ℂ) :
    mpullback Iℝ (𝓡 2) roundAffineChart sphereAreaForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] =
        4 / (1 + normSq z) ^ 2 := by
  let a : TangentSpace Iℝ z := (1 : ℂ)
  let b : TangentSpace Iℝ z := Complex.I
  refine (mpullback_apply_pair (I := Iℝ) (I' := 𝓡 2)
    roundAffineChart sphereAreaForm.val z a b).trans ?_
  refine (SmoothBundleForm.eval₂_apply sphereAreaForm (roundAffineChart z) _ _).symm.trans ?_
  rw [eval₂_sphereAreaForm, mvfderiv_coe_mfderiv_roundAffineChart,
    mvfderiv_coe_mfderiv_roundAffineChart, roundAffineChart_coe]
  have hp : ofLp (coordsEquiv.symm (affineSphere z)) = affineSphere z :=
    coordsEquiv.apply_symm_apply _
  rw [hp]
  exact affineSphere_tripleProduct z

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem hasMFDerivAt_scaledRoundAffineChart (c : ℝ) (z : ℂ) :
    HasMFDerivAt Iℝ (𝓡 2) (fun w : ℂ ↦ roundAffineChart (c • w)) z
      (c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z)) := by
  let l : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hl : HasMFDerivAt Iℝ Iℝ l z l := l.hasFDerivAt.hasMFDerivAt
  have h := ((contMDiff_roundAffineChart (c • z)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : (mfderiv Iℝ (𝓡 2) roundAffineChart (c • z)).comp l =
      c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) := by
    ext v
    exact map_smul (mfderiv Iℝ (𝓡 2) roundAffineChart (c • z)) c v
  exact hc ▸ h.comp z hl

private theorem eval₂_scaledRoundAffineChart (c : ℝ) (z : ℂ) :
    sphereAreaForm.eval₂ (roundAffineChart (c • z))
      (c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) (1 : ℂ))
      (c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) Complex.I) =
        4 * c ^ 2 / (1 + normSq (c • z)) ^ 2 := by
  rw [SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right]
  have he : sphereAreaForm.eval₂ (roundAffineChart (c • z))
      (mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) (1 : ℂ))
      (mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) Complex.I) =
        4 / (1 + normSq (c • z)) ^ 2 := by
    rw [SmoothBundleForm.eval₂_apply]
    let a : TangentSpace Iℝ (c • z) := (1 : ℂ)
    let b : TangentSpace Iℝ (c • z) := Complex.I
    exact (mpullback_apply_pair (I := Iℝ) (I' := 𝓡 2) roundAffineChart sphereAreaForm.val
      (c • z) a b).symm.trans (mpullback_roundAffineChart_sphereAreaForm (c • z))
  rw [he, smul_eq_mul, smul_eq_mul]
  ring

private abbrev trineScaleReal : ℝ := (Real.sqrt 3)⁻¹

private theorem coe_trineScaleReal : (trineScaleReal : ℂ) = trineDiscScale := by
  rw [trineScaleReal, Complex.ofReal_inv, trineDiscScale]

private theorem roundTrineDisc_eq_coordinates :
    roundTrineDisc = fun z ↦ (OnePoint.homeomorphSphere OnePoint.infty,
      roundAffineChart (trineScaleReal • z), roundAffineChart ((-trineScaleReal) • z)) := by
  funext z
  simp [roundTrineDisc, trineDisc, roundAffineChart, Complex.real_smul, trineDiscScale]

/-- The round-coordinate trine disk extends smoothly over the affine plane. -/
theorem contMDiff_roundTrineDisc : ContMDiff Iℝ I₃ ∞ roundTrineDisc := by
  have hScale (c : ℝ) : ContMDiff Iℝ Iℝ ∞ (fun z : ℂ ↦ c • z) :=
    (c • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff
  rw [roundTrineDisc_eq_coordinates]
  exact contMDiff_const.prodMk
    ((contMDiff_roundAffineChart.comp (hScale trineScaleReal)).prodMk
      (contMDiff_roundAffineChart.comp (hScale (-trineScaleReal))))

private theorem mfderiv_roundTrineDisc_apply (z v : ℂ) :
    mfderiv Iℝ I₃ roundTrineDisc z v =
      (0, trineScaleReal • mfderiv Iℝ (𝓡 2) roundAffineChart (trineScaleReal • z) v,
        (-trineScaleReal) • mfderiv Iℝ (𝓡 2) roundAffineChart ((-trineScaleReal) • z) v) := by
  let w₀ : UnitSphere := OnePoint.homeomorphSphere OnePoint.infty
  have hD := (hasMFDerivAt_const (I := Iℝ) (I' := 𝓡 2) (x := z) (c := w₀)).prodMk
    ((hasMFDerivAt_scaledRoundAffineChart trineScaleReal z).prodMk
      (hasMFDerivAt_scaledRoundAffineChart (-trineScaleReal) z))
  rw [roundTrineDisc_eq_coordinates, hD.mfderiv]
  rfl

/-- The round product form pulls back to this radial density on the explicit disc. -/
theorem roundTrineDisc_areaDensity (z : ℂ) :
    mpullback Iℝ I₃ roundTrineDisc trineProductForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] =
        (8 / 3 : ℝ) / (1 + ‖z‖ ^ 2 / 3) ^ 2 := by
  let c := trineScaleReal
  let u : TangentSpace Iℝ z := (1 : ℂ)
  let v : TangentSpace Iℝ z := Complex.I
  let a : TangentSpace I₃ (roundTrineDisc z) := mfderiv Iℝ I₃ roundTrineDisc z u
  let b : TangentSpace I₃ (roundTrineDisc z) := mfderiv Iℝ I₃ roundTrineDisc z v
  refine (mpullback_apply_pair (I := Iℝ) (I' := I₃)
    roundTrineDisc trineProductForm.val z u v).trans ?_
  refine (SmoothBundleForm.eval₂_apply trineProductForm (roundTrineDisc z) a b).symm.trans ?_
  have ha : a = (0, c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) (1 : ℂ),
      (-c) • mfderiv Iℝ (𝓡 2) roundAffineChart ((-c) • z) (1 : ℂ)) :=
    mfderiv_roundTrineDisc_apply z 1
  have hb : b = (0, c • mfderiv Iℝ (𝓡 2) roundAffineChart (c • z) Complex.I,
      (-c) • mfderiv Iℝ (𝓡 2) roundAffineChart ((-c) • z) Complex.I) :=
    mfderiv_roundTrineDisc_apply z Complex.I
  simp only [trineProductForm, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply]
  rw [ha, hb, roundTrineDisc_eq_coordinates]
  rw [eval₂_scaledRoundAffineChart, eval₂_scaledRoundAffineChart]
  change sphereAreaForm.eval₂ (OnePoint.homeomorphSphere OnePoint.infty) 0 0 +
    (4 * c ^ 2 / (1 + normSq (c • z)) ^ 2 +
      4 * (-c) ^ 2 / (1 + normSq ((-c) • z)) ^ 2) = _
  have hzero : sphereAreaForm.eval₂ (OnePoint.homeomorphSphere OnePoint.infty) 0 0 = 0 :=
    SmoothBundleForm.eval₂_zero_left sphereAreaForm _ _
  rw [hzero, zero_add]
  have hc : c ^ 2 = 1 / 3 := by
    rw [← normSq_trineDiscScale, ← coe_trineScaleReal, Complex.normSq_ofReal, pow_two]
  rw [neg_smul, normSq_neg, neg_sq, Complex.real_smul, normSq_mul, Complex.normSq_ofReal,
    ← pow_two, hc, ← Complex.sq_norm]
  ring

/-- The explicit round trine disk has symplectic area `2π` for the outward forms
on the three unit spheres. -/
theorem area_roundTrineDisc :
    ∫ z in closedBall (0 : ℂ) 1,
      mpullback Iℝ I₃ roundTrineDisc trineProductForm.val z
        ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] =
      2 * Real.pi := by
  simp_rw [roundTrineDisc_areaDensity]
  exact integral_closedBall_trineAreaDensity

end JainFirst
