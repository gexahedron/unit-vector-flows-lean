module

public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# The half-plane coordinate of a marked disc as a change of variables

For a marked disc `d`, the output half-plane coordinate `w = outputHalfPlaneCoordinate d z` (the
Möbius map sending the output puncture to `∞` and the inputs to the real marks
`finiteCoordinate d`) is holomorphic and injective on the open disc. Its real Jacobian is a
rotation-scaling, so `‖dw‖² ≤ |det dw|`, and integrals of `|det dw| · g ∘ w` over the open disc are
integrals of `g` over the image (Mathlib's change of variables).

This is the conformal invariance of the curvature integral used in Seidel, *Fukaya Categories and
Picard–Lefschetz Theory*, §8g after (8.12): the curvature two-form is estimated in the half-plane
coordinate, where the neck annuli have fixed modulus, and integrated back on the disc.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

variable {n : ℕ} (d : PolygonDomain n)

/-- The complex derivative of the half-plane coordinate. -/
def halfPlaneDerivative (z : ℂ) : ℂ :=
  (2 * Complex.I / (1 - (d.puncture 0)⁻¹ * z) ^ 2) * (d.puncture 0)⁻¹

private theorem outputFormula :
    outputHalfPlaneCoordinate d = fun z ↦ inverseCayley ((d.puncture 0)⁻¹ * z) := by
  funext z
  rw [outputHalfPlaneCoordinate, DomainTree.outputFrame_toFun_eq]

private theorem inverseCayley_hasDerivAt' {w : ℂ} (hw : w ≠ 1) :
    HasDerivAt inverseCayley (2 * Complex.I / (1 - w) ^ 2) w := by
  have hN : HasDerivAt (fun z : ℂ ↦ Complex.I * (1 + z)) Complex.I w := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id w).const_add 1).const_mul Complex.I)
  have hD : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) w := by
    simpa only [id_eq] using ((hasDerivAt_id w).const_sub 1)
  have h := hN.div hD (show 1 - w ≠ 0 from sub_ne_zero.mpr hw.symm)
  have he : (Complex.I * (1 - w) - Complex.I * (1 + w) * (-1)) / (1 - w) ^ 2 =
      2 * Complex.I / (1 - w) ^ 2 := by
    congr 1
    ring
  rw [he] at h
  exact h

theorem openDisc_mem_surface {z : ℂ} (hz : z ∈ openDisc) : z ∈ d.surface := by
  refine ⟨ball_subset_closedBall hz, ?_⟩
  rintro ⟨i, hi⟩
  have hlt : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  have heq : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
  linarith

private theorem pole_avoid {z : ℂ} (hz : z ∈ openDisc) : (d.puncture 0)⁻¹ * z ≠ 1 := by
  intro he
  have hp : d.puncture 0 ≠ 0 := Complex.exp_ne_zero _
  have hh := congrArg (fun w : ℂ ↦ d.puncture 0 * w) he
  simp only [← mul_assoc, mul_inv_cancel₀ hp, one_mul, mul_one] at hh
  exact (openDisc_mem_surface d hz).2 ⟨0, hh.symm⟩

/-- The half-plane coordinate is holomorphic on the open disc. -/
theorem hasDerivAt_outputHalfPlaneCoordinate {z : ℂ} (hz : z ∈ openDisc) :
    HasDerivAt (outputHalfPlaneCoordinate d) (halfPlaneDerivative d z) z := by
  have hc : HasDerivAt (fun z : ℂ ↦ (d.puncture 0)⁻¹ * z) (d.puncture 0)⁻¹ z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (d.puncture 0)⁻¹)
  rw [outputFormula]
  exact (inverseCayley_hasDerivAt' (pole_avoid d hz)).comp z hc

theorem hasFDerivAt_outputHalfPlaneCoordinate {z : ℂ} (hz : z ∈ openDisc) :
    HasFDerivAt (outputHalfPlaneCoordinate d)
      ((ContinuousLinearMap.toSpanSingleton ℂ (halfPlaneDerivative d z)).restrictScalars ℝ) z :=
  (hasDerivAt_outputHalfPlaneCoordinate d hz).hasFDerivAt.restrictScalars ℝ

theorem fderiv_outputHalfPlaneCoordinate {z : ℂ} (hz : z ∈ openDisc) :
    fderiv ℝ (outputHalfPlaneCoordinate d) z =
      (ContinuousLinearMap.toSpanSingleton ℂ (halfPlaneDerivative d z)).restrictScalars ℝ :=
  (hasFDerivAt_outputHalfPlaneCoordinate d hz).fderiv

theorem norm_fderiv_outputHalfPlaneCoordinate_le {z : ℂ} (hz : z ∈ openDisc) :
    ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ≤ ‖halfPlaneDerivative d z‖ := by
  rw [fderiv_outputHalfPlaneCoordinate d hz]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, norm_mul]
  rw [mul_comm]

theorem det_fderiv_outputHalfPlaneCoordinate {z : ℂ} (hz : z ∈ openDisc) :
    (fderiv ℝ (outputHalfPlaneCoordinate d) z).det = ‖halfPlaneDerivative d z‖ ^ 2 := by
  rw [fderiv_outputHalfPlaneCoordinate d hz]
  have he : ((ContinuousLinearMap.toSpanSingleton ℂ (halfPlaneDerivative d z)) : ℂ →ₗ[ℂ] ℂ) =
      halfPlaneDerivative d z • LinearMap.id := by
    ext
    simp
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars, he,
    LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
    pow_one, mul_one, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- The Jacobian of the half-plane coordinate dominates the square of its operator norm. -/
theorem norm_fderiv_sq_le_abs_det {z : ℂ} (hz : z ∈ openDisc) :
    ‖fderiv ℝ (outputHalfPlaneCoordinate d) z‖ ^ 2 ≤
      |(fderiv ℝ (outputHalfPlaneCoordinate d) z).det| := by
  rw [det_fderiv_outputHalfPlaneCoordinate d hz, abs_of_nonneg (by positivity)]
  gcongr
  exact norm_fderiv_outputHalfPlaneCoordinate_le d hz

theorem outputHalfPlaneCoordinate_injOn : InjOn (outputHalfPlaneCoordinate d) openDisc :=
  fun _ hz _ hu he ↦ (fromOutputHalfPlane_left d (openDisc_mem_surface d hz)).symm.trans
    ((congrArg (fromOutputHalfPlane d) he).trans (fromOutputHalfPlane_left d (openDisc_mem_surface d hu)))

/-- **Change of variables to the half-plane.** For a nonnegative integrable density `g` on `ℂ`,
`|det dw| · g ∘ w` is integrable on the open disc and its integral is at most `∫ g`. -/
theorem integrableOn_jacobian_and_le {g : ℂ → ℝ} (hg0 : ∀ w, 0 ≤ g w) (hg : Integrable g) :
    IntegrableOn (fun z ↦ |(fderiv ℝ (outputHalfPlaneCoordinate d) z).det| *
        g (outputHalfPlaneCoordinate d z)) openDisc ∧
      ∫ z in openDisc, |(fderiv ℝ (outputHalfPlaneCoordinate d) z).det| *
        g (outputHalfPlaneCoordinate d z) ≤ ∫ w, g w := by
  have hs : MeasurableSet openDisc := isOpen_ball.measurableSet
  have hf' : ∀ z ∈ openDisc, HasFDerivWithinAt (outputHalfPlaneCoordinate d)
      (fderiv ℝ (outputHalfPlaneCoordinate d) z) openDisc z := fun z hz ↦
    (hasFDerivAt_outputHalfPlaneCoordinate d hz).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hinj := outputHalfPlaneCoordinate_injOn d
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf' hinj g).1
    hg.integrableOn
  have hE := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj g
  simp only [smul_eq_mul] at hI hE
  refine ⟨hI, ?_⟩
  rw [← hE]
  exact setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)

end JainFirst.Unconditional.Extraction.EnergyArea
