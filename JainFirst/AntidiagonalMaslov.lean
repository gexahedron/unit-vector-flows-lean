module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc
public import TauCeti.LinearAlgebra.TotallyReal.Graph
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-!
# The antidiagonal Maslov index from the two sphere charts

The affine frame of the tangent line along the cap is scaled by `1 + ‖w‖²`.
In the inverse chart the frame then has coefficient `-z⁻²`, where `z` is the
parameter of the unit disk. Its inverse on the boundary has determinant of
winding number two. The antidiagonal is the graph of negative conjugation in
the inverse chart of the first sphere and the affine chart of the second.
-/

public noncomputable section

open TauCeti Metric Filter
open scoped unitInterval Manifold ComplexConjugate

namespace JainFirst

/-- The affine sphere coordinate of the collapsed-boundary disk in its interior. -/
def antidiagonalCapAffineParameter (z : ℂ) : ℂ :=
  z / (Real.sqrt (1 - Complex.normSq z) : ℂ)

/-- The rescaled affine frame has coefficient `-z⁻²` in the inverted chart.
The radial factor cancels exactly throughout the overlap. -/
theorem antidiagonalCapFrame_transition {z : ℂ} (hz : z ≠ 0) (hi : Complex.normSq z < 1) :
    let w := antidiagonalCapAffineParameter z
    let v : ℂ := (1 + Complex.normSq w : ℝ)
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      ⟨(w : OnePoint ℂ), v⟩).2 = -(z ^ 2)⁻¹ := by
  let r := Real.sqrt (1 - Complex.normSq z)
  let w := antidiagonalCapAffineParameter z
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.2 hi)
  have hr2 : r ^ 2 = 1 - Complex.normSq z := Real.sq_sqrt (sub_nonneg.2 hi.le)
  have hw : w ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.2 hr.ne')
  have hnorm : r ^ 2 * (1 + Complex.normSq w) = 1 := by
    change r ^ 2 * (1 + Complex.normSq (z / (r : ℂ))) = 1
    rw [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
    have hn : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    linarith
  have hInv : (w ^ 2)⁻¹ = (z ^ 2)⁻¹ * (r : ℂ) ^ 2 := by
    change ((z / (r : ℂ)) ^ 2)⁻¹ = _
    rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
  change (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      ⟨(w : OnePoint ℂ), ((1 + Complex.normSq w : ℝ) : ℂ)⟩).2 = _
  rw [OnePoint.trivializationAt_infty_apply_coe hw, hInv, neg_mul, mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, hnorm, Complex.ofReal_one, mul_one]

/-- In the inverse chart of the first sphere and affine chart of the second,
the Riemann sphere's antidiagonal sends `s` to `-conj s`. -/
theorem antipode_invChart_symm_eq_affine (s : ℂ) :
    OnePoint.antipode (OnePoint.invChart.symm s) = ((-conj s : ℂ) : OnePoint ℂ) := by
  by_cases hs : s = 0
  · subst s
    simp
  · rw [OnePoint.invChart_symm_of_ne_zero hs, OnePoint.antipode_coe (inv_ne_zero hs),
      map_inv₀, inv_inv]

/-- A real-linear equivalence sending a coordinate to its negative conjugate. -/
def antidiagonalChartConjugation : ℂ ≃L[ℝ] ℂ :=
  Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

/-- The tangent plane of the antidiagonal in the inverse and affine charts. -/
def antidiagonalChartPlane : Submodule ℝ (ℂ × ℂ) :=
  conjGraph antidiagonalChartConjugation (ContinuousLinearMap.id ℝ ℂ)

/-- In product coordinates the antidiagonal tangent plane is the graph of negative conjugation. -/
theorem mem_antidiagonalChartPlane (p : ℂ × ℂ) :
    p ∈ antidiagonalChartPlane ↔ p.2 = -conj p.1 := by
  rw [antidiagonalChartPlane, mem_conjGraph]
  simp only [antidiagonalChartConjugation, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.neg_apply, Complex.conjCLE_apply, ContinuousLinearMap.id_apply]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro h
    exact ⟨p.2, Prod.ext (by rw [h]; simp) rfl⟩

/-- The charted antidiagonal embedding. -/
def antidiagonalInProductChart (s : ℂ) : ℂ × ℂ := (s, -conj s)

/-- The range of the real derivative of the charted embedding is the antidiagonal plane. -/
theorem range_fderiv_antidiagonalInProductChart (s : ℂ) :
    LinearMap.range (fderiv ℝ antidiagonalInProductChart s).toLinearMap =
      antidiagonalChartPlane := by
  let f := (ContinuousLinearMap.id ℝ ℂ).prod (-Complex.conjCLE.toContinuousLinearMap)
  have hf : fderiv ℝ antidiagonalInProductChart s = f := by
    change fderiv ℝ (fun z => f z) s = f
    exact f.fderiv
  rw [hf]
  ext p
  rw [LinearMap.mem_range, mem_antidiagonalChartPlane]
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩

/-- The constant antidiagonal tangent plane is maximal totally real. -/
theorem isMaximalTotallyReal_antidiagonalChartPlane :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ)
      antidiagonalChartPlane := by
  apply isMaximalTotallyReal_conjGraph_id
  intro z
  simp [antidiagonalChartConjugation, smul_eq_mul, Complex.conj_I]

private def inverseFrameUnit (z : Circle) : ℂˣ :=
  Units.mk0 (-((z : ℂ) ^ 2)) (neg_ne_zero.2 (pow_ne_zero _ (Circle.coe_ne_zero z)))

/-- The inverse frame at the boundary acts on the first factor by `-z²`. -/
def antidiagonalBoundaryInverseFrame (z : Circle) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.smulLeft (inverseFrameUnit z)).prodCongr
    (ContinuousLinearEquiv.refl ℂ ℂ)

/-- The frame change from boundary chart coordinates to disk coordinates. -/
theorem antidiagonalBoundaryInverseFrame_apply (z : Circle) (p : ℂ × ℂ) :
    antidiagonalBoundaryInverseFrame z p = (-((z : ℂ) ^ 2) * p.1, p.2) := by
  unfold antidiagonalBoundaryInverseFrame
  rfl

/-- The boundary inverse frame cancels the coefficient of the sphere chart frame. -/
theorem antidiagonalBoundaryInverseFrame_cancel (z : Circle) (p : ℂ × ℂ) :
    antidiagonalBoundaryInverseFrame z (-((z : ℂ) ^ 2)⁻¹ * p.1, p.2) = p := by
  rw [antidiagonalBoundaryInverseFrame_apply]
  apply Prod.ext
  · dsimp
    erw [← mul_assoc, neg_mul_neg,
      mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero z)), one_mul]
  · rfl

private theorem det_antidiagonalBoundaryInverseFrame (z : Circle) :
    LinearMap.det (antidiagonalBoundaryInverseFrame z).toLinearEquiv.toLinearMap =
      -((z : ℂ) ^ 2) := by
  have h : (antidiagonalBoundaryInverseFrame z).toLinearEquiv.toLinearMap =
      (LinearMap.mulLeft ℂ (-((z : ℂ) ^ 2))).prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
    LinearMap.ext fun p => antidiagonalBoundaryInverseFrame_apply z p
  rw [h, LinearMap.det_prodMap, LinearMap.det_mulLeft, LinearMap.det_id, mul_one]

private theorem continuous_antidiagonalBoundaryInverseFrame :
    Continuous fun z : Circle => (antidiagonalBoundaryInverseFrame z : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
  have h (z : Circle) : (antidiagonalBoundaryInverseFrame z : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) =
      ((-((z : ℂ) ^ 2)) • ContinuousLinearMap.id ℂ ℂ).prodMap (ContinuousLinearMap.id ℂ ℂ) :=
    ContinuousLinearMap.ext fun p => antidiagonalBoundaryInverseFrame_apply z p
  simp_rw [h]
  have h₁ : Continuous fun z : Circle => (-((z : ℂ) ^ 2)) • ContinuousLinearMap.id ℂ ℂ := by
    fun_prop
  exact Continuous.prod_mapL ℂ h₁ continuous_const

/-- The loop obtained by reading the antidiagonal tangent plane in the cap frame. -/
def antidiagonalCapMaslovLoop : TotallyRealLoop (ℂ × ℂ) :=
  (TotallyRealLoop.const isMaximalTotallyReal_antidiagonalChartPlane).map
    (fun t => antidiagonalBoundaryInverseFrame (Circle.expLoop t))
    (continuous_antidiagonalBoundaryInverseFrame.comp Circle.expLoop.continuous)
    (congrArg antidiagonalBoundaryInverseFrame
      (Circle.expLoop.source.trans Circle.expLoop.target.symm))

/-- The determinant of the boundary inverse frame winds twice, so its action on
the antidiagonal tangent plane has Maslov index four. -/
theorem maslovIndex_antidiagonalCapMaslovLoop : antidiagonalCapMaslovLoop.maslovIndex = 4 := by
  let δ := (Path.refl (-1 : Circle)).mul (Circle.expLoop.map (continuous_pow 2))
  have hδ (t : I) :
      LinearMap.det
          (antidiagonalBoundaryInverseFrame (Circle.expLoop t)).toLinearEquiv.toLinearMap =
        ‖LinearMap.det
          (antidiagonalBoundaryInverseFrame (Circle.expLoop t)).toLinearEquiv.toLinearMap‖ *
            (δ t : ℂ) := by
    rw [det_antidiagonalBoundaryInverseFrame]
    have hn : ‖-((Circle.expLoop t : ℂ) ^ 2)‖ = 1 := by
      rw [norm_neg, norm_pow, Circle.norm_coe, one_pow]
    have hp : δ t = (-1 : Circle) * (Circle.expLoop t) ^ 2 := by
      simp only [δ, Path.mul_apply, Path.refl_apply, Path.map_coe, Function.comp_apply]
    rw [hn, Complex.ofReal_one, one_mul, hp]
    simp
  unfold antidiagonalCapMaslovLoop
  rw [(TotallyRealLoop.const isMaximalTotallyReal_antidiagonalChartPlane).maslovIndex_map
    _ _ _ δ hδ]
  norm_num [δ]

/-- The complex unit disk used to parametrize the first sphere factor. -/
abbrev AntidiagonalCapDisk := closedBall (0 : ℂ) 1

private theorem normSq_capDisk_le (z : AntidiagonalCapDisk) : Complex.normSq (z : ℂ) ≤ 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := by
    have h := z.property
    change dist (z : ℂ) 0 ≤ 1 at h
    simpa only [dist_zero_right] using h
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg (z : ℂ)]

/-- The disk mapping onto the first sphere, with its boundary collapsed to infinity. -/
def antidiagonalCapSphere (z : AntidiagonalCapDisk) : OnePoint ℂ :=
  if Complex.normSq (z : ℂ) < 1 then ↑(antidiagonalCapAffineParameter (z : ℂ)) else OnePoint.infty

private theorem antidiagonalCapSphere_eq_inverse (z : AntidiagonalCapDisk) (hz : (z : ℂ) ≠ 0) :
    antidiagonalCapSphere z =
      OnePoint.invChart.symm ((Real.sqrt (1 - Complex.normSq (z : ℂ)) : ℂ) / (z : ℂ)) := by
  by_cases hi : Complex.normSq (z : ℂ) < 1
  · have hr := Real.sqrt_pos.2 (sub_pos.2 hi)
    rw [antidiagonalCapSphere, ite_eq_left hi,
      OnePoint.invChart_symm_of_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hz),
      inv_div]
    rfl
  · have he : Complex.normSq (z : ℂ) = 1 := le_antisymm (normSq_capDisk_le z) (le_of_not_gt hi)
    simp [antidiagonalCapSphere, he]

private theorem continuous_capNormSq : Continuous fun z : AntidiagonalCapDisk =>
    Complex.normSq (z : ℂ) :=
  Complex.continuous_normSq.comp continuous_subtype_val

private theorem eventually_capInterior {z : AntidiagonalCapDisk}
    (hz : Complex.normSq (z : ℂ) < 1) :
    ∀ᶠ y : AntidiagonalCapDisk in nhds z, Complex.normSq (y : ℂ) < 1 :=
  (isOpen_lt continuous_capNormSq continuous_const).mem_nhds hz

private theorem eventually_capOffCenter {z : AntidiagonalCapDisk}
    (hz : (z : ℂ) ≠ 0) : ∀ᶠ y : AntidiagonalCapDisk in nhds z, (y : ℂ) ≠ 0 :=
  (isOpen_ne_fun continuous_subtype_val continuous_const).mem_nhds hz

private theorem continuousAt_capAffine {z : AntidiagonalCapDisk} (hz : Complex.normSq (z : ℂ) < 1) :
    ContinuousAt (fun y : AntidiagonalCapDisk => antidiagonalCapAffineParameter (y : ℂ)) z := by
  have hSub : Continuous fun y : AntidiagonalCapDisk => 1 - Complex.normSq (y : ℂ) :=
    continuous_const.sub continuous_capNormSq
  have hr : Continuous fun y : AntidiagonalCapDisk =>
      (Real.sqrt (1 - Complex.normSq (y : ℂ)) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hSub)
  exact continuous_subtype_val.continuousAt.div hr.continuousAt
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 hz)).ne')

/-- The sphere cap is continuous at the collapsed boundary as well as in the finite chart. -/
theorem continuous_antidiagonalCapSphere : Continuous antidiagonalCapSphere := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hi : Complex.normSq (z : ℂ) < 1
  · refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_capAffine hi)).congr ?_
    filter_upwards [eventually_capInterior hi] with y hy
    simp [antidiagonalCapSphere, hy]
  · have hn : (z : ℂ) ≠ 0 := by
      intro e
      simp [e] at hi
    have hr : Continuous fun y : AntidiagonalCapDisk =>
        (Real.sqrt (1 - Complex.normSq (y : ℂ)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.sub continuous_capNormSq))
    have hq := hr.continuousAt.div continuous_subtype_val.continuousAt hn
    have hinv : Continuous (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
      refine continuousOn_univ.mp ?_
      simpa only [OpenPartialHomeomorph.symm_source, OnePoint.invChart_target] using
        (OnePoint.invChart.symm : OpenPartialHomeomorph ℂ (OnePoint ℂ)).continuousOn
    refine (hinv.continuousAt.comp hq).congr ?_
    filter_upwards [eventually_capOffCenter hn] with y hy
    exact (antidiagonalCapSphere_eq_inverse y hy).symm

private def antidiagonalCapFrameCoefficient (z : AntidiagonalCapDisk) : ℂ :=
  if Complex.normSq (z : ℂ) < 1 then ((1 + Complex.normSq
    (antidiagonalCapAffineParameter (z : ℂ)) : ℝ) : ℂ) else -((z : ℂ) ^ 2)⁻¹

/-- The continuous tangent-line frame over the cap, read in the preferred pointwise chart. -/
def antidiagonalCapFrameVector (z : AntidiagonalCapDisk) :
    TangentSpace 𝓘(ℂ, ℂ) (antidiagonalCapSphere z) :=
  antidiagonalCapFrameCoefficient z

private def tangentAt (x : OnePoint ℂ) (v : ℂ) : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ) :=
  ⟨x, v⟩

private def antidiagonalCapFrame (z : AntidiagonalCapDisk) :
    TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ) :=
  tangentAt (antidiagonalCapSphere z) (antidiagonalCapFrameCoefficient z)

private theorem antidiagonalCapFrame_infinity_chart (z : AntidiagonalCapDisk) (hz : (z : ℂ) ≠ 0) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      (antidiagonalCapFrame z)).2 = -((z : ℂ) ^ 2)⁻¹ := by
  unfold antidiagonalCapFrame antidiagonalCapFrameCoefficient antidiagonalCapSphere
  by_cases hi : Complex.normSq (z : ℂ) < 1
  · simp only [ite_eq_left hi]
    exact antidiagonalCapFrame_transition hz hi
  · simp only [ite_eq_right hi]
    exact OnePoint.trivializationAt_infty_apply_infty _

/-- The chosen nonzero tangent vectors vary continuously over the disk, including its boundary. -/
theorem continuous_antidiagonalCapFrame : Continuous
    (fun z => (⟨antidiagonalCapSphere z, antidiagonalCapFrameVector z⟩ :
      TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) := by
  change Continuous antidiagonalCapFrame
  rw [continuous_iff_continuousAt]
  intro z
  refine (FiberBundle.continuousAt_totalSpace ℂ antidiagonalCapFrame).2
    ⟨continuous_antidiagonalCapSphere.continuousAt, ?_⟩
  change ContinuousAt
    (fun y => (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (antidiagonalCapSphere z)
      (antidiagonalCapFrame y)).2) z
  by_cases hi : Complex.normSq (z : ℂ) < 1
  · rw [antidiagonalCapSphere, ite_eq_left hi]
    have h : ContinuousAt (fun y : AntidiagonalCapDisk =>
        ((1 + Complex.normSq (antidiagonalCapAffineParameter (y : ℂ)) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add
          (Complex.continuous_normSq.continuousAt.comp (continuousAt_capAffine hi)))
    refine h.congr ?_
    filter_upwards [eventually_capInterior hi] with y hy
    unfold antidiagonalCapFrame antidiagonalCapFrameCoefficient antidiagonalCapSphere
    simp only [ite_eq_left hy]
    exact (OnePoint.trivializationAt_coe_apply_coe _ _ _).symm
  · rw [antidiagonalCapSphere, ite_eq_right hi]
    have hn : (z : ℂ) ≠ 0 := by
      intro e
      simp [e] at hi
    have h : ContinuousAt (fun y : AntidiagonalCapDisk => -((y : ℂ) ^ 2)⁻¹) z :=
      (continuous_subtype_val.continuousAt.pow 2).inv₀ (pow_ne_zero _ hn) |>.neg
    refine h.congr ?_
    filter_upwards [eventually_capOffCenter hn] with y hy
    exact (antidiagonalCapFrame_infinity_chart y hy).symm

/-- The finite-chart scale and the inverse-chart boundary coefficient never vanish. -/
theorem antidiagonalCapFrameVector_ne_zero (z : AntidiagonalCapDisk) :
    antidiagonalCapFrameVector z ≠ 0 := by
  change antidiagonalCapFrameCoefficient z ≠ (0 : ℂ)
  unfold antidiagonalCapFrameCoefficient
  split_ifs with h
  · have hn := Complex.normSq_nonneg (antidiagonalCapAffineParameter (z : ℂ))
    have hpos : 0 < 1 + Complex.normSq (antidiagonalCapAffineParameter (z : ℂ)) := by linarith
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  · have hz : (z : ℂ) ≠ 0 := by intro e; simp [e] at h
    exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hz))

/-- A point of the complex circle considered as a point of the closed unit disk. -/
def antidiagonalCapBoundary (z : Circle) : AntidiagonalCapDisk :=
  ⟨(z : ℂ), by
    change dist (z : ℂ) 0 ≤ 1
    rw [dist_zero_right, Circle.norm_coe]⟩

/-- The boundary goes to infinity in the first sphere, whose antipode is the second factor at 0. -/
theorem antidiagonalCapSphere_boundary (z : Circle) :
    antidiagonalCapSphere (antidiagonalCapBoundary z) = (OnePoint.infty : OnePoint ℂ) := by
  have hz : Complex.normSq (z : ℂ) = 1 := by simp [← Complex.sq_norm]
  unfold antidiagonalCapSphere
  change (if Complex.normSq (z : ℂ) < 1 then _ else OnePoint.infty) = OnePoint.infty
  simp [hz]

/-- The antidiagonal cap in the product, with the second sphere fixed at the affine origin. -/
def antidiagonalCapDisc : C(AntidiagonalCapDisk, OnePoint ℂ × OnePoint ℂ) :=
  ⟨fun z => (antidiagonalCapSphere z, ((0 : ℂ) : OnePoint ℂ)),
    continuous_antidiagonalCapSphere.prodMk continuous_const⟩

/-- The cap boundary lies on the Riemann sphere's antidiagonal. -/
theorem antidiagonalCapDisc_boundary (z : Circle) :
    (antidiagonalCapDisc (antidiagonalCapBoundary z)).2 =
      OnePoint.antipode (antidiagonalCapDisc (antidiagonalCapBoundary z)).1 := by
  change ((0 : ℂ) : OnePoint ℂ) =
    OnePoint.antipode (antidiagonalCapSphere (antidiagonalCapBoundary z))
  rw [antidiagonalCapSphere_boundary]
  simp

/-- The inverse frame used in the Maslov loop inverts the actual disk frame in the two
preferred boundary charts, with the second sphere's frame constant. -/
theorem antidiagonalBoundaryInverseFrame_cancel_capFrame (z : Circle) (p : ℂ × ℂ) :
    antidiagonalBoundaryInverseFrame z
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (OnePoint.infty : OnePoint ℂ)
          ⟨antidiagonalCapSphere (antidiagonalCapBoundary z),
            antidiagonalCapFrameVector (antidiagonalCapBoundary z)⟩).2 * p.1, p.2) = p := by
  change antidiagonalBoundaryInverseFrame z
    ((trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      (antidiagonalCapFrame (antidiagonalCapBoundary z))).2 * p.1, p.2) = p
  rw [antidiagonalCapFrame_infinity_chart (antidiagonalCapBoundary z) (Circle.coe_ne_zero z)]
  exact antidiagonalBoundaryInverseFrame_cancel z p

/-- The pulled-back plane is the image of the actual chart tangent plane under the inverse frame. -/
theorem antidiagonalCapMaslovLoop_apply (t : I) :
    antidiagonalCapMaslovLoop t = (antidiagonalChartPlane).map
      (((antidiagonalBoundaryInverseFrame (Circle.expLoop t)).toLinearEquiv :
        (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)).restrictScalars ℝ) := by
  unfold antidiagonalCapMaslovLoop
  rw [TotallyRealLoop.map_apply, TotallyRealLoop.const_apply]

/-- The circle inclusion in the cap disk preserves its complex coordinate. -/
theorem antidiagonalCapBoundary_coe (z : Circle) :
    (antidiagonalCapBoundary z : ℂ) = (z : ℂ) := by
  unfold antidiagonalCapBoundary
  rfl

/-- The cap is the affine radial map in the interior and the point at infinity on the boundary. -/
theorem antidiagonalCapSphere_apply (z : AntidiagonalCapDisk) :
    antidiagonalCapSphere z = if Complex.normSq (z : ℂ) < 1 then
      ((z / (Real.sqrt (1 - Complex.normSq (z : ℂ)) : ℂ) : ℂ) : OnePoint ℂ)
      else OnePoint.infty := by
  unfold antidiagonalCapSphere antidiagonalCapAffineParameter
  rfl

/-- The product cap keeps the affine origin in its second factor. -/
theorem antidiagonalCapDisc_apply (z : AntidiagonalCapDisk) :
    antidiagonalCapDisc z = (antidiagonalCapSphere z, ((0 : ℂ) : OnePoint ℂ)) := by
  unfold antidiagonalCapDisc
  rfl

end JainFirst
