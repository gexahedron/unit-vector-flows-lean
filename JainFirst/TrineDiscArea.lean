module

public import JainFirst.TrineDiscs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Area of the trine disc

In the product of Riemann spheres with each Fubini–Study area form scaled to
area `4π`, pulling the sum form back to the explicit trine disc gives a radial
density. Integrating it over the closed unit disc gives area `2π`.
-/

@[expose] public noncomputable section

open Metric Set MeasureTheory TauCeti ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace JainFirst

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℝ₃" => ModelWithCorners.prod Iℝ (ModelWithCorners.prod Iℝ Iℝ)

private def areaDensity (r : ℝ) : ℝ := (8 / 3) / (1 + r ^ 2 / 3) ^ 2

private theorem integral_radialArea : ∫ r in (0 : ℝ)..1, r * areaDensity r = 1 := by
  have hd (x : ℝ) : 0 < 1 + x ^ 2 / 3 := by positivity
  have hf (r : ℝ) : HasDerivAt (fun x : ℝ => -4 * (1 + x ^ 2 / 3)⁻¹)
      (r * areaDensity r) r := by
    have hp := (((hasDerivAt_pow 2 r).div_const 3).const_add 1).inv (hd r).ne'
    convert hp.const_mul (-4) using 1
    simp only [areaDensity]
    field_simp
    ring
  have hi : IntervalIntegrable (fun r : ℝ => r * areaDensity r) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_id.mul (continuous_const.div
      ((continuous_const.add ((continuous_id.pow 2).div_const 3)).pow 2)
      (fun x => pow_ne_zero _ (hd x).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) hi]
  norm_num

private theorem integral_closedBall_radialArea :
    ∫ z in closedBall (0 : ℂ) 1, areaDensity ‖z‖ = 2 * Real.pi := by
  rw [← integral_indicator measurableSet_closedBall]
  have heq : (closedBall (0 : ℂ) 1).indicator (fun z => areaDensity ‖z‖) =
      fun z => (Iic (1 : ℝ)).indicator areaDensity ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ≤ 1 <;> simp [hz]
  rw [heq, integral_fun_norm_addHaar (volume : Measure ℂ)]
  have hin : (fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1) •
      (Iic (1 : ℝ)).indicator areaDensity r) =
      (Iic (1 : ℝ)).indicator (fun r => r * areaDensity r) := by
    funext r
    by_cases hr : r ≤ 1 <;> simp [hr, Complex.finrank_real_complex, smul_eq_mul]
  rw [hin, setIntegral_indicator measurableSet_Iic]
  have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc (0 : ℝ) 1 := by
    ext r
    rfl
  rw [hinter, ← intervalIntegral.integral_of_le zero_le_one, integral_radialArea]
  simp [Complex.finrank_real_complex, Measure.real, Complex.volume_ball, smul_eq_mul,
    two_mul]

/-- The radial trine density integrates to area `2π` over the closed unit disk. -/
theorem integral_closedBall_trineAreaDensity :
    ∫ z in closedBall (0 : ℂ) 1, (8 / 3 : ℝ) / (1 + ‖z‖ ^ 2 / 3) ^ 2 = 2 * Real.pi :=
  integral_closedBall_radialArea

private theorem hasMFDerivAt_affineMul (c z : ℂ) :
    HasMFDerivAt Iℝ Iℝ (fun y : ℂ => ((c * y : ℂ) : OnePoint ℂ)) z
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) := by
  constructor
  · exact OnePoint.continuous_coe.continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt
  · have hchart : writtenInExtChartAt Iℝ Iℝ z
        (fun y : ℂ => ((c * y : ℂ) : OnePoint ℂ)) = fun y => c * y := by
      funext y
      simp [writtenInExtChartAt, OnePoint.chartAt_coe]
    rw [hchart, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
    change HasFDerivAt (fun y : ℂ => c * y)
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) z
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id z).const_mul c).hasFDerivAt.restrictScalars ℝ

private theorem mfderiv_trineDisc_apply (z v : ℂ) :
    mfderiv Iℝ Iℝ₃ trineDisc z v = (0, trineDiscScale * v, -(trineDiscScale * v)) := by
  let c := trineDiscScale
  have hc := hasMFDerivAt_affineMul c z
  have hn := hasMFDerivAt_affineMul (-c) z
  have hd := (hasMFDerivAt_const (I := Iℝ) (I' := Iℝ)
    (x := z) (c := (OnePoint.infty : OnePoint ℂ))).prodMk (hc.prodMk hn)
  have he : (fun y : ℂ => (OnePoint.infty, ↑(c * y), ↑(-c * y))) = trineDisc := by
    funext y
    simp [trineDisc, c, neg_mul]
  rw [he] at hd
  rw [hd.mfderiv]
  change ((0 : ℂ), v * trineDiscScale, v * (-trineDiscScale)) = _
  rw [mul_neg, mul_comm v]

/-- The area form of total area `4π` on each Riemann-sphere factor. -/
def trineRiemannForm : SmoothTwoForm Iℝ₃ RiemannTrineProduct :=
  let single : SmoothTwoForm Iℝ (OnePoint ℂ) := (4 * Real.pi) • OnePoint.fubiniStudyForm
  single.prod (single.prod single)

private theorem eval_trineDiscForm (z : ℂ) :
    mpullback Iℝ Iℝ₃ trineDisc trineRiemannForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] = areaDensity ‖z‖ := by
  let u : TangentSpace Iℝ z := (1 : ℂ)
  let v : TangentSpace Iℝ z := Complex.I
  let a : TangentSpace Iℝ₃ (trineDisc z) := mfderiv Iℝ Iℝ₃ trineDisc z u
  let b : TangentSpace Iℝ₃ (trineDisc z) := mfderiv Iℝ Iℝ₃ trineDisc z v
  refine (mpullback_apply_pair (I := Iℝ) (I' := Iℝ₃) trineDisc trineRiemannForm.val
    z u v).trans ?_
  refine (SmoothBundleForm.eval₂_apply trineRiemannForm (trineDisc z) a b).symm.trans ?_
  have ha : a = (0, trineDiscScale, -trineDiscScale) := by
    simpa only [mul_one] using mfderiv_trineDisc_apply z 1
  have hb : b = (0, trineDiscScale * Complex.I, -(trineDiscScale * Complex.I)) :=
    mfderiv_trineDisc_apply z Complex.I
  simp only [trineRiemannForm, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    SmoothForm.eval₂_smul, OnePoint.eval₂_fubiniStudyForm]
  rw [ha, hb]
  simp only [trineDisc, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    map_zero, mul_zero, Complex.zero_im, map_neg, neg_mul_neg]
  have hIm : (conj trineDiscScale * (trineDiscScale * Complex.I)).im =
      Complex.normSq trineDiscScale := by
    rw [← mul_assoc, mul_comm (conj trineDiscScale) trineDiscScale,
      Complex.mul_conj, Complex.mul_I_im, Complex.ofReal_re]
  rw [hIm]
  have hNorm : ‖trineDiscScale * z‖ ^ 2 = ‖z‖ ^ 2 / 3 := by
    rw [Complex.sq_norm, Complex.normSq_mul, normSq_trineDiscScale, ← Complex.sq_norm]
    ring
  simp only [OnePoint.fubiniStudyDensity_def, norm_neg, hNorm, normSq_trineDiscScale, areaDensity]
  have hden : (1 + ‖z‖ ^ 2 / 3 : ℝ) ≠ 0 := by positivity
  generalize 1 + ‖z‖ ^ 2 / 3 = d at hden ⊢
  simp only [smul_eq_mul, mul_zero, zero_add]
  field_simp [Real.pi_ne_zero, hden]
  ring

/-- The relative disc has symplectic area `2π` in the product of area-`4π` spheres. -/
theorem area_trineDisc :
    ∫ z in closedBall (0 : ℂ) 1,
      mpullback Iℝ Iℝ₃ trineDisc trineRiemannForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] = 2 * Real.pi := by
  simp_rw [eval_trineDiscForm]
  exact integral_closedBall_radialArea

end JainFirst
