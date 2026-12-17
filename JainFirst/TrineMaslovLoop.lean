module

public import JainFirst.TrineDiscs
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Maslov loop at the trine disc boundary

Rotating the affine sphere coordinate by a unit complex number rotates the
inverse coordinate at infinity by its reciprocal. Along the trine disc, this
makes the determinant of the action on the three chart coordinates wind once.
-/

public noncomputable section

open TauCeti
open scoped unitInterval

namespace JainFirst

/-- The product of the complex coordinate spaces at infinity, zero, and zero. -/
abbrev TrineComplexCoordinates := ℂ × ℂ × ℂ

private def nonzeroCircleUnit (z : Circle) : ℂˣ := Units.mk0 z (Circle.coe_ne_zero z)

/-- The rotation in the inverse chart of the first factor and the two affine charts. -/
def trineBoundaryRotation (z : Circle) :
    TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates :=
  let u := nonzeroCircleUnit z
  let mul := ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
  (mul u⁻¹).prodCongr ((mul u).prodCongr (mul u))

@[simp]
theorem trineBoundaryRotation_apply (z : Circle) (p : TrineComplexCoordinates) :
    trineBoundaryRotation z p = (((z : ℂ)⁻¹ * p.1), (z : ℂ) * p.2.1, (z : ℂ) * p.2.2) := by
  unfold trineBoundaryRotation
  rfl

/-- The inverse-coordinate rotation cancels one of the affine-coordinate factors. -/
theorem det_trineBoundaryRotation (z : Circle) :
    LinearMap.det (trineBoundaryRotation z).toLinearEquiv.toLinearMap = z := by
  let w : ℂ := z
  have h : (trineBoundaryRotation z).toLinearEquiv.toLinearMap =
      (LinearMap.mulLeft ℂ w⁻¹).prodMap
        ((LinearMap.mulLeft ℂ w).prodMap (LinearMap.mulLeft ℂ w)) := by
    exact LinearMap.ext fun p => trineBoundaryRotation_apply z p
  rw [h, LinearMap.det_prodMap, LinearMap.det_prodMap]
  simp only [LinearMap.det_mulLeft]
  exact (mul_assoc w⁻¹ w w).symm.trans (by rw [inv_mul_cancel₀ (Circle.coe_ne_zero z), one_mul])

private theorem continuous_trineBoundaryRotation :
    Continuous fun z : Circle => (trineBoundaryRotation z :
      TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates) := by
  have h (z : Circle) : (trineBoundaryRotation z :
      TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates) =
      (((z : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).prodMap
        (((z : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
          ((z : ℂ) • ContinuousLinearMap.id ℂ ℂ))) := by
    exact ContinuousLinearMap.ext fun p => trineBoundaryRotation_apply z p
  simp_rw [h, ← Circle.coe_inv]
  have h₁ : Continuous fun z : Circle =>
      (z : ℂ) • ContinuousLinearMap.id ℂ ℂ := by fun_prop
  have h₂ : Continuous fun z : Circle =>
      (↑z⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ := h₁.comp continuous_inv
  exact Continuous.prod_mapL ℂ h₂ (Continuous.prod_mapL ℂ h₁ h₁)

/-- The loop obtained by rotating a starting maximal totally real subspace. -/
def trineRotatingMaslovLoop {L : Submodule ℝ TrineComplexCoordinates}
    (hL : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ TrineComplexCoordinates Complex.I).restrictScalars ℝ) L) :
    TotallyRealLoop TrineComplexCoordinates :=
  (TotallyRealLoop.const hL).map (fun t => trineBoundaryRotation (Circle.expLoop t))
    (continuous_trineBoundaryRotation.comp Circle.expLoop.continuous)
    (congrArg trineBoundaryRotation (Circle.expLoop.source.trans Circle.expLoop.target.symm))

/-- The once-winding determinant gives Maslov index two. -/
theorem maslovIndex_trineRotatingMaslovLoop {L : Submodule ℝ TrineComplexCoordinates}
    (hL : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ TrineComplexCoordinates Complex.I).restrictScalars ℝ) L) :
    (trineRotatingMaslovLoop hL).maslovIndex = 2 := by
  unfold trineRotatingMaslovLoop
  rw [(TotallyRealLoop.const hL).maslovIndex_map _ _ _ Circle.expLoop (fun t => by
    rw [det_trineBoundaryRotation, Circle.norm_coe]
    simp)]
  simp [Circle.degree_expLoop]

/-- The inverse product chart with the first factor based at infinity. -/
def trineComplexChartInverse (p : TrineComplexCoordinates) : RiemannTrineProduct :=
  (OnePoint.invChart.symm p.1, OnePoint.affineChart.symm p.2.1, OnePoint.affineChart.symm p.2.2)

/-- The multiplication action on the affine coordinate, fixing infinity. -/
def rotateOnePoint (z : Circle) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim OnePoint.infty fun a => ((z : ℂ) * a : ℂ)

private theorem rotateOnePoint_invChart (z : Circle) (w : ℂ) :
    rotateOnePoint z (OnePoint.invChart.symm w) =
      OnePoint.invChart.symm ((z : ℂ)⁻¹ * w) := by
  by_cases hw : w = 0
  · subst w
    simp [rotateOnePoint]
  · have hzw : ((z : ℂ)⁻¹ * w) ≠ 0 := mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero z)) hw
    rw [OnePoint.invChart_symm_of_ne_zero hw, OnePoint.invChart_symm_of_ne_zero hzw]
    change ↑((z : ℂ) * w⁻¹) = (↑(((z : ℂ)⁻¹ * w)⁻¹) : OnePoint ℂ)
    rw [mul_inv_rev, inv_inv, mul_comm]

/-- The complex rotation is the actual coordinate expression of the diagonal sphere rotation. -/
theorem trineComplexChartInverse_rotation (z : Circle) (p : TrineComplexCoordinates) :
    trineComplexChartInverse (trineBoundaryRotation z p) =
      (rotateOnePoint z (trineComplexChartInverse p).1,
        rotateOnePoint z (trineComplexChartInverse p).2.1,
        rotateOnePoint z (trineComplexChartInverse p).2.2) := by
  simp only [trineBoundaryRotation_apply, trineComplexChartInverse, OnePoint.affineChart_symm_apply]
  rw [rotateOnePoint_invChart]
  rfl

/-- In the product chart the trine disc is the complex line with coordinates `0, az, -az`. -/
theorem trineDisc_eq_chartInverse (z : ℂ) :
    trineDisc z = trineComplexChartInverse (0, trineDiscScale * z, -(trineDiscScale * z)) := by
  simp [trineDisc, trineComplexChartInverse]

private def packSphereCoords (v : Fin 3 → ℝ) : ℂ × ℝ :=
  (⟨v 0, -v 1⟩, v 2)

private theorem packSphereCoords_add (v w : Fin 3 → ℝ) :
    packSphereCoords (v + w) = packSphereCoords v + packSphereCoords w := by
  apply Prod.ext
  · exact Complex.ext (by rfl) (by simp [packSphereCoords, add_comm])
  · rfl

private theorem packSphereCoords_neg (v : Fin 3 → ℝ) :
    packSphereCoords (-v) = -packSphereCoords v := by
  apply Prod.ext
  · exact Complex.ext (by rfl) (by simp [packSphereCoords])
  · rfl

private theorem packSphereCoords_eq_zero (v : Fin 3 → ℝ) : packSphereCoords v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h₀ := congrArg (fun p : ℂ × ℝ => p.1.re) h
    have h₁ := congrArg (fun p : ℂ × ℝ => p.1.im) h
    have h₂ := congrArg Prod.snd h
    funext i
    fin_cases i
    · exact h₀
    · simpa [packSphereCoords] using h₁
    · exact h₂
  · rintro rfl
    simp [packSphereCoords, Complex.ext_iff]

private def stereoCoefficient (w : ℂ) : ℝ := 2 * (1 + Complex.normSq w)⁻¹

private def finiteMoment (w : ℂ) : ℂ × ℝ :=
  (stereoCoefficient w • w, 1 - stereoCoefficient w)

private theorem finiteMoment_eq (w : ℂ) :
    finiteMoment w = packSphereCoords (OnePoint.sphereCoords w) := by
  rw [OnePoint.sphereCoords_coe]
  apply Prod.ext
  · apply Complex.ext
    · change (stereoCoefficient w • w).re = (1 + Complex.normSq w)⁻¹ * (2 * w.re)
      rw [Complex.smul_re]
      unfold stereoCoefficient
      ring
    · change (stereoCoefficient w • w).im = -((1 + Complex.normSq w)⁻¹ * -(2 * w.im))
      rw [Complex.smul_im]
      unfold stereoCoefficient
      ring
  · change 1 - stereoCoefficient w = (1 + Complex.normSq w)⁻¹ * (Complex.normSq w - 1)
    have h : 1 + Complex.normSq w ≠ 0 := by linarith [Complex.normSq_nonneg w]
    unfold stereoCoefficient
    field_simp
    ring

open scoped ComplexConjugate in
private theorem invChart_symm_eq_antipode (w : ℂ) :
    OnePoint.invChart.symm w = OnePoint.antipode ((-conj w : ℂ) : OnePoint ℂ) := by
  by_cases hw : w = 0
  · subst w
    simp
  · have hc : -conj w ≠ 0 := by simpa using hw
    rw [OnePoint.invChart_symm_of_ne_zero hw, OnePoint.antipode_coe hc]
    simp

/-- The sum of the three round sphere vectors, in the product chart and real coordinates. -/
def trineChartMoment (p : TrineComplexCoordinates) : ℂ × ℝ :=
  -finiteMoment (-Complex.conjCLE p.1) + (finiteMoment p.2.1 + finiteMoment p.2.2)

private theorem trineChartMoment_eq (p : TrineComplexCoordinates) :
    trineChartMoment p = packSphereCoords
      (OnePoint.sphereCoords (trineComplexChartInverse p).1 +
        (OnePoint.sphereCoords (trineComplexChartInverse p).2.1 +
          OnePoint.sphereCoords (trineComplexChartInverse p).2.2)) := by
  unfold trineChartMoment trineComplexChartInverse
  simp only [finiteMoment_eq, packSphereCoords_add, invChart_symm_eq_antipode,
    OnePoint.sphereCoords_antipode, packSphereCoords_neg, OnePoint.affineChart_symm_apply,
    Complex.conjCLE_apply]

/-- The zero set of the chart expression is the trine regular level in this chart. -/
theorem trineChartMoment_eq_zero_iff (p : TrineComplexCoordinates) :
    trineChartMoment p = 0 ↔ trineMomentCoordinates
      ((OnePoint.homeomorphSphere (trineComplexChartInverse p).1),
        (OnePoint.homeomorphSphere (trineComplexChartInverse p).2.1),
        (OnePoint.homeomorphSphere (trineComplexChartInverse p).2.2)) = 0 := by
  rw [trineChartMoment_eq, packSphereCoords_eq_zero, trineMomentCoordinates_eq_zero_iff,
    trineMoment_eq_zero_iff]
  simp only [OnePoint.coe_homeomorphSphere]
  rw [← WithLp.ofLp_eq_zero, WithLp.ofLp_add, WithLp.ofLp_add]

private theorem differentiable_finiteMoment : Differentiable ℝ finiteMoment := by
  have hn : Differentiable ℝ Complex.normSq := by
    have h : (Complex.normSq : ℂ → ℝ) = fun w => w.re * w.re + w.im * w.im :=
      funext Complex.normSq_apply
    rw [h]
    have hr := Complex.reCLM.differentiable
    have hi := Complex.imCLM.differentiable
    exact (hr.mul hr).add (hi.mul hi)
  have h₁ : Differentiable ℝ (fun _ : ℂ => (1 : ℝ)) := differentiable_const _
  have hdenom : ∀ w : ℂ, 1 + Complex.normSq w ≠ 0 :=
    fun w => by linarith [Complex.normSq_nonneg w]
  have hc : Differentiable ℝ stereoCoefficient := ((h₁.add hn).inv hdenom).const_mul 2
  exact (hc.smul differentiable_id).prodMk (h₁.sub hc)

private theorem differentiable_trineChartMoment : Differentiable ℝ trineChartMoment := by
  unfold trineChartMoment
  exact (differentiable_finiteMoment.comp (Complex.conjCLE.differentiable.comp
    differentiable_fst).neg).neg.add ((differentiable_finiteMoment.comp
      (differentiable_fst.comp differentiable_snd)).add
        (differentiable_finiteMoment.comp (differentiable_snd.comp differentiable_snd)))

private def rotateMoment (z : Circle) : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  let A := (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)) (nonzeroCircleUnit z)
  (A.restrictScalars ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private theorem finiteMoment_rotate (z : Circle) (w : ℂ) :
    finiteMoment ((z : ℂ) * w) = rotateMoment z (finiteMoment w) := by
  have hz : Complex.normSq (z : ℂ) = 1 := by simp [← Complex.sq_norm]
  have hw : stereoCoefficient ((z : ℂ) * w) = stereoCoefficient w := by
    simp [stereoCoefficient, Complex.normSq_mul, hz]
  unfold finiteMoment
  rw [hw]
  apply Prod.ext
  · change stereoCoefficient w • ((z : ℂ) * w) = (z : ℂ) * (stereoCoefficient w • w)
    rw [Complex.real_smul, Complex.real_smul]
    ring
  · rfl

open scoped ComplexConjugate in
private theorem trineChartMoment_rotation (z : Circle) (p : TrineComplexCoordinates) :
    trineChartMoment (trineBoundaryRotation z p) = rotateMoment z (trineChartMoment p) := by
  have hc : -Complex.conjCLE ((z : ℂ)⁻¹ * p.1) = (z : ℂ) * (-Complex.conjCLE p.1) := by
    rw [Complex.conjCLE_apply, Complex.conjCLE_apply, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj, mul_neg]
  simp only [trineChartMoment, trineBoundaryRotation_apply, hc, finiteMoment_rotate,
    map_add, map_neg]

/-- The tangent plane of the trine regular level in the complex product chart. -/
def trineChartTangent (p : TrineComplexCoordinates) : Submodule ℝ TrineComplexCoordinates :=
  (fderiv ℝ trineChartMoment p).ker

/-- The tangent planes rotate by the derivative of the coordinate action. -/
theorem trineChartTangent_rotation (z : Circle) (p : TrineComplexCoordinates) :
    trineChartTangent (trineBoundaryRotation z p) = (trineChartTangent p).map
      ((trineBoundaryRotation z).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  let A := (trineBoundaryRotation z).restrictScalars ℝ
  let B := rotateMoment z
  have hd : (fderiv ℝ trineChartMoment (A p)).comp A.toContinuousLinearMap =
      B.toContinuousLinearMap.comp (fderiv ℝ trineChartMoment p) := by
    have heq : trineChartMoment ∘ A = B ∘ trineChartMoment :=
      funext fun q => trineChartMoment_rotation z q
    have hA := (differentiable_trineChartMoment (A p)).hasFDerivAt.comp p
      (A.toContinuousLinearMap.hasFDerivAt (x := p))
    have hB := (B.toContinuousLinearMap.hasFDerivAt (x := trineChartMoment p)).comp p
      (differentiable_trineChartMoment p).hasFDerivAt
    rw [heq] at hA
    exact hA.unique hB
  have hd_apply (w : TrineComplexCoordinates) :
      fderiv ℝ trineChartMoment (A p) (A w) = B (fderiv ℝ trineChartMoment p w) :=
    DFunLike.congr_fun hd w
  ext v
  change fderiv ℝ trineChartMoment (A p) v = 0 ↔ ∃ w, fderiv ℝ trineChartMoment p w = 0 ∧ A w = v
  constructor
  · intro hv
    refine ⟨A.symm v, B.injective ?_, A.apply_symm_apply v⟩
    rw [map_zero, ← hd_apply, A.apply_symm_apply, hv]
  · rintro ⟨w, hw, rfl⟩
    rw [hd_apply, hw, map_zero]

/-- The rotation carries the chart coordinates of the disc at `1` to those at `z`. -/
theorem trineBoundaryRotation_disc (z : Circle) :
    trineBoundaryRotation z (0, trineDiscScale, -trineDiscScale) =
      (0, trineDiscScale * (z : ℂ), -(trineDiscScale * (z : ℂ))) := by
  simp [mul_comm]

private theorem fderiv_finiteMoment_apply (w v : ℂ) :
    fderiv ℝ finiteMoment w v =
      (stereoCoefficient w • v -
          (4 * (w.re * v.re + w.im * v.im) / (1 + Complex.normSq w)^2) • w,
        4 * (w.re * v.re + w.im * v.im) / (1 + Complex.normSq w)^2) := by
  have hRe := Complex.reCLM.hasFDerivAt (x := w)
  have hIm := Complex.imCLM.hasFDerivAt (x := w)
  have hn := (hRe.mul hRe).add (hIm.mul hIm)
  change HasFDerivAt (fun u : ℂ => u.re * u.re + u.im * u.im) _ w at hn
  have hnorm : (fun u : ℂ => u.re * u.re + u.im * u.im) = Complex.normSq :=
    funext fun u => (Complex.normSq_apply u).symm
  rw [hnorm] at hn
  have h₁ : HasFDerivAt (fun _ : ℂ => (1 : ℝ)) (0 : ℂ →L[ℝ] ℝ) w :=
    hasFDerivAt_const 1 w
  have hdenom : (fun _ : ℂ => (1 : ℝ)) w + Complex.normSq w ≠ 0 := by
    linarith [Complex.normSq_nonneg w]
  have hc := ((hasFDerivAt_inv hdenom).comp w (h₁.add hn)).const_mul 2
  have hF : HasFDerivAt finiteMoment _ w := (hc.smul (hasFDerivAt_id w)).prodMk (h₁.sub hc)
  rw [hF.fderiv]
  apply Prod.ext
  · simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Pi.add_apply, id_eq,
      stereoCoefficient, smul_eq_mul, zero_add]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  · simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      zero_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Function.comp_apply, smul_eq_mul, zero_add]
    ring

private theorem fderiv_trineChartMoment_apply (p v : TrineComplexCoordinates) :
    fderiv ℝ trineChartMoment p v =
      -fderiv ℝ finiteMoment (-Complex.conjCLE p.1) (-Complex.conjCLE v.1) +
        (fderiv ℝ finiteMoment p.2.1 v.2.1 + fderiv ℝ finiteMoment p.2.2 v.2.2) := by
  let fst : TrineComplexCoordinates →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let snd : TrineComplexCoordinates →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let thd : TrineComplexCoordinates →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let first := -Complex.conjCLE.toContinuousLinearMap.comp fst
  have hh (A : TrineComplexCoordinates →L[ℝ] ℂ) :=
    (differentiable_finiteMoment (A p)).hasFDerivAt.comp p (A.hasFDerivAt (x := p))
  have h := (hh first).neg.add ((hh snd).add (hh thd))
  change fderiv ℝ (-finiteMoment ∘ first + (finiteMoment ∘ snd + finiteMoment ∘ thd)) p v = _
  rw [h.fderiv]
  rfl

private def trineInitialChartPoint : TrineComplexCoordinates :=
  (0, trineDiscScale, -trineDiscScale)

private theorem mem_trineInitialChartTangent (v : TrineComplexCoordinates) :
    v ∈ trineChartTangent trineInitialChartPoint ↔
      v.2.1.re = -(4 / 3) * v.1.re ∧ v.2.2.re = -(4 / 3) * v.1.re ∧
        v.2.1.im + v.2.2.im = (4 / 3) * v.1.im := by
  have hScaleIm : trineDiscScale.im = 0 := by simp [trineDiscScale, Complex.inv_im]
  have hScaleSq : trineDiscScale.re ^ 2 = 1 / 3 := by
    have h := normSq_trineDiscScale
    rw [Complex.normSq_apply, hScaleIm, zero_mul, add_zero] at h
    simpa [pow_two] using h
  have hScaleNe : trineDiscScale.re ≠ 0 := by
    intro h
    norm_num [h] at hScaleSq
  change fderiv ℝ trineChartMoment trineInitialChartPoint v = 0 ↔ _
  rw [fderiv_trineChartMoment_apply, fderiv_finiteMoment_apply, fderiv_finiteMoment_apply,
    fderiv_finiteMoment_apply, Prod.ext_iff, Complex.ext_iff]
  simp only [trineInitialChartPoint, Complex.conjCLE_apply, map_zero, neg_zero,
    normSq_trineDiscScale, Complex.normSq_neg, Complex.zero_re, Complex.zero_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, hScaleIm, stereoCoefficient,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, zero_mul, mul_zero, zero_add, neg_neg, zero_div, smul_eq_mul]
  norm_num
  have hSqMul (r : ℝ) : trineDiscScale.re ^ 2 * r = (1 / 3) * r := by rw [hScaleSq]
  constructor
  · rintro ⟨⟨hr, hi⟩, hv⟩
    have hEq : v.2.1.re = v.2.2.re := by
      apply mul_left_cancel₀ hScaleNe
      linarith
    exact ⟨by nlinarith [hSqMul v.2.1.re, hSqMul v.2.2.re],
      by nlinarith [hSqMul v.2.1.re, hSqMul v.2.2.re], by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨?_, by linarith⟩, by rw [h₁, h₂]; ring⟩
    rw [h₁, h₂]
    nlinarith [hSqMul v.1.re]

private abbrev chartComplexStructure :
    TrineComplexCoordinates →ₗ[ℝ] TrineComplexCoordinates :=
  (LinearMap.lsmul ℂ TrineComplexCoordinates Complex.I).restrictScalars ℝ

private theorem chartComplexStructure_apply (v : TrineComplexCoordinates) :
    chartComplexStructure v =
      (⟨-v.1.im, v.1.re⟩, ⟨-v.2.1.im, v.2.1.re⟩, ⟨-v.2.2.im, v.2.2.re⟩) := by
  change (Complex.I * v.1, Complex.I * v.2.1, Complex.I * v.2.2) = _
  simp [Prod.ext_iff, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem maximalTotallyReal_trineInitialChartTangent :
    IsMaximalTotallyReal chartComplexStructure (trineChartTangent trineInitialChartPoint) := by
  rw [isMaximalTotallyReal_iff]
  let L := trineChartTangent trineInitialChartPoint
  change IsCompl L (L.map chartComplexStructure)
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv'
    obtain ⟨hw₀, hw₁, hw₂⟩ := (mem_trineInitialChartTangent w).mp hw
    rw [chartComplexStructure_apply] at hv ⊢
    obtain ⟨hv₀, hv₁, hv₂⟩ := (mem_trineInitialChartTangent _).mp hv
    change -w.2.1.im = -(4 / 3) * -w.1.im at hv₀
    change -w.2.2.im = -(4 / 3) * -w.1.im at hv₁
    change w.2.1.re + w.2.2.re = (4 / 3) * w.1.re at hv₂
    simp only [Prod.ext_iff, Complex.ext_iff, Prod.fst_zero, Prod.snd_zero,
      Complex.zero_re, Complex.zero_im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let a := (4 * v.1.re - 3 * (v.2.1.re + v.2.2.re)) / 12
    let d := (4 * v.1.im - 3 * (v.2.1.im + v.2.2.im)) / 12
    let u : TrineComplexCoordinates :=
      (⟨a, v.1.im - d⟩, ⟨-(4 / 3) * a, v.2.1.im + (4 / 3) * d⟩,
        ⟨-(4 / 3) * a, v.2.2.im + (4 / 3) * d⟩)
    let w : TrineComplexCoordinates :=
      (⟨d, a - v.1.re⟩, ⟨-(4 / 3) * d, -(4 / 3) * a - v.2.1.re⟩,
        ⟨-(4 / 3) * d, -(4 / 3) * a - v.2.2.re⟩)
    have hu : u ∈ L := (mem_trineInitialChartTangent u).mpr ⟨rfl, rfl, by dsimp [u, d]; ring⟩
    have hw : w ∈ L := (mem_trineInitialChartTangent w).mpr ⟨rfl, rfl, by dsimp [w, a]; ring⟩
    refine Submodule.mem_sup.mpr ⟨u, hu, chartComplexStructure w, ⟨w, hw, rfl⟩, ?_⟩
    rw [chartComplexStructure_apply]
    simp only [u, w, Prod.ext_iff, Complex.ext_iff, Prod.fst_add, Prod.snd_add,
      Complex.add_re, Complex.add_im]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- The actual loop of tangent planes along the boundary of the trine disc. -/
def trineDiscMaslovLoop : TotallyRealLoop TrineComplexCoordinates :=
  trineRotatingMaslovLoop maximalTotallyReal_trineInitialChartTangent

/-- In the product chart the Maslov loop follows the tangent planes of the trine regular level. -/
theorem trineDiscMaslovLoop_apply (t : I) :
    trineDiscMaslovLoop t =
      trineChartTangent (0, trineDiscScale * (Circle.expLoop t : ℂ),
        -(trineDiscScale * (Circle.expLoop t : ℂ))) := by
  unfold trineDiscMaslovLoop trineRotatingMaslovLoop
  rw [TotallyRealLoop.map_apply, TotallyRealLoop.const_apply, ← trineBoundaryRotation_disc,
    trineChartTangent_rotation]
  rfl

/-- The explicit trine disc has boundary Maslov index two in the product trivialization. -/
theorem maslovIndex_trineDiscMaslovLoop : trineDiscMaslovLoop.maslovIndex = 2 :=
  maslovIndex_trineRotatingMaslovLoop _

/-- The chart moment map is a submersion along the boundary of the trine disc. -/
theorem surjective_fderiv_trineChartMoment_boundary (t : I) :
    Function.Surjective (fderiv ℝ trineChartMoment (0, trineDiscScale * (Circle.expLoop t : ℂ),
      -(trineDiscScale * (Circle.expLoop t : ℂ)))) := by
  let D := fderiv ℝ trineChartMoment (0, trineDiscScale * (Circle.expLoop t : ℂ),
    -(trineDiscScale * (Circle.expLoop t : ℂ)))
  have hL := trineDiscMaslovLoop.isMaximalTotallyReal t
  rw [trineDiscMaslovLoop_apply] at hL
  change IsMaximalTotallyReal chartComplexStructure D.ker at hL
  have h := Submodule.finrank_add_eq_of_isCompl hL.isCompl
  have hinj : Function.Injective (chartComplexStructure.domRestrict D.ker) :=
    (smul_right_injective (M := TrineComplexCoordinates) Complex.I_ne_zero).comp
      Subtype.val_injective
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj] at h
  have hker : Module.finrank ℝ D.ker = 3 := by
    change Module.finrank ℝ D.ker + Module.finrank ℝ D.ker =
      Module.finrank ℝ TrineComplexCoordinates at h
    have hdim : Module.finrank ℝ TrineComplexCoordinates = 6 := by
      simp [TrineComplexCoordinates, Module.finrank_prod, Complex.finrank_real_complex]
    rw [hdim] at h
    generalize Module.finrank ℝ D.ker = k at h ⊢
    omega
  change Function.Surjective D.toLinearMap
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hD := D.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ (LinearMap.range D.toLinearMap) + Module.finrank ℝ D.ker = _ at hD
  simp only [TrineComplexCoordinates, Module.finrank_prod, Complex.finrank_real_complex, hker]
    at hD ⊢
  simp only [Module.finrank_self]
  omega

end JainFirst
