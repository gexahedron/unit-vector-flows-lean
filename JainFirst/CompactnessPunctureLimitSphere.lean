module

public import JainFirst.CompactnessPunctureLimit
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Finite-area pseudoholomorphic planes extend to the sphere

Inversion `w ↦ w⁻¹` is holomorphic on the punctured plane, so it preserves the
Cauchy–Riemann equation and transforms the symplectic area density by its area distortion
`‖w‖⁻⁴`. A finite-area pseudoholomorphic map on the exterior of a disc into a compact
Hausdorff boundaryless symplectic manifold therefore has a limit at infinity, and its
inverted map extends smoothly across the origin. A finite-area plane extends to a smooth
pseudoholomorphic map on the Riemann sphere `OnePoint ℂ`.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Precomposing a real-linear map of the plane with a complex multiplication scales the
value of a two-form on the images of `1` and `I` by the squared modulus. -/
private theorem eval₂_mul_eq_norm_sq_mul (x : M) (L : ℂ →L[ℝ] TangentSpace I x) (c : ℂ) :
    form.eval₂ x (L c) (L (c * Complex.I)) =
      ‖c‖ ^ 2 * form.eval₂ x (L 1) (L Complex.I) := by
  have h₁ := (L : ℂ →ₗ[ℝ] TangentSpace I x).apply_eq_re_smul_one_add_im_smul_I c
  have h₂ := (L : ℂ →ₗ[ℝ] TangentSpace I x).apply_eq_re_smul_one_add_im_smul_I (c * Complex.I)
  simp only [ContinuousLinearMap.coe_coe, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_sub, add_zero] at h₁ h₂
  rw [h₁, h₂]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, smul_eq_mul]
  rw [SmoothBundleForm.eval₂_swap form x (L Complex.I) (L 1), Complex.sq_norm,
    Complex.normSq_apply]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] in
private theorem mfderiv_comp_inv_apply {u : ℂ → M} {w : ℂ} (hw : w ≠ 0)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u w⁻¹) (t : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ u z⁻¹) w t = mfderiv 𝓘(ℝ, ℂ) I u w⁻¹ (-(w ^ 2)⁻¹ * t) := by
  have hinv : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z⁻¹) w
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(w ^ 2)⁻¹)).restrictScalars ℝ) :=
    ((hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have h := (hu.hasMFDerivAt.comp w hinv).mfderiv
  rw [show (fun z ↦ u z⁻¹) = u ∘ (fun z : ℂ ↦ z⁻¹) from rfl, h]
  change mfderiv 𝓘(ℝ, ℂ) I u w⁻¹
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(w ^ 2)⁻¹)).restrictScalars ℝ) t) = _
  congr 1
  simp [mul_comm]
  rfl

open Classical in
/-- **Smooth removal at infinity.** A `C³` pseudoholomorphic map on the exterior of a disc into a
compact Hausdorff boundaryless symplectic manifold, for a smooth tame almost complex structure,
with finite symplectic area, has a limit `q` at infinity. The inverted map, filled by `q` at the
origin, is smooth on the inverted disc and satisfies the Cauchy–Riemann equation there. -/
theorem exists_contMDiffOn_update_comp_inv_of_finite_area
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 R)ᶜ)
    (hCR : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (closedBall 0 R)ᶜ) :
    ∃ q, Tendsto u (cocompact ℂ) (𝓝 q) ∧
      let v := Function.update (fun w ↦ u w⁻¹) 0 q
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (ball 0 R⁻¹) ∧
        ∀ z ∈ ball (0 : ℂ) R⁻¹, mfderiv 𝓘(ℝ, ℂ) I v z Complex.I =
          J (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ)) := by
  let s := ball (0 : ℂ) R⁻¹ \ {0}
  have hs : IsOpen s := isOpen_ball.sdiff isClosed_singleton
  have hmaps : MapsTo (fun w : ℂ ↦ w⁻¹) s (closedBall 0 R)ᶜ :=
    mapsTo_inv_ball_diff_singleton_compl_closedBall (𝕜 := ℂ) R
  have hO : IsOpen (closedBall (0 : ℂ) R)ᶜ := isClosed_closedBall.isOpen_compl
  have hinv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (fun w : ℂ ↦ w⁻¹) s :=
    contMDiffOn_iff_contDiffOn.mpr ((contDiffOn_inv ℝ).mono fun _ hz ↦ hz.2)
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I 3 (fun w ↦ u w⁻¹) s := hu.comp hinv hmaps
  have hdu (w : ℂ) (hw : w ∈ s) : MDifferentiableAt 𝓘(ℝ, ℂ) I u w⁻¹ :=
    (hu.contMDiffAt (hO.mem_nhds (hmaps hw))).mdifferentiableAt (by norm_num)
  have hCRv (w : ℂ) (hw : w ∈ s) : mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ u z⁻¹) w Complex.I =
      J (u w⁻¹) (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ u z⁻¹) w (1 : ℂ)) := by
    rw [mfderiv_comp_inv_apply hw.2 (hdu w hw), mfderiv_comp_inv_apply hw.2 (hdu w hw),
      mul_one]
    let L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u w⁻¹
    let A : E →L[ℝ] E := J.toEndomorphism (u w⁻¹)
    exact (L : ℂ →ₗ[ℝ] E).apply_mul_I_eq_of_apply_I_eq (A := (A : E →ₗ[ℝ] E))
      (hCR _ (hmaps hw)) (J.apply_apply _) _
  have hareav : IntegrableOn (boundaryAreaDensity form (fun z ↦ u z⁻¹) univ) s := by
    have himg : IntegrableOn (boundaryAreaDensity form u univ) ((fun w : ℂ ↦ w⁻¹) '' s) :=
      harea.mono_set hmaps.image_subset
    rw [integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w (hw : w ∈ s) ↦ differentiableAt_inv_iff.2 hw.2) hs.measurableSet
      inv_injective.injOn] at himg
    refine himg.congr_fun (fun w hw ↦ ?_) hs.measurableSet
    simp only [boundaryAreaDensity, mfderivWithin_univ, smul_eq_mul, deriv_inv]
    rw [mfderiv_comp_inv_apply hw.2 (hdu w hw), mfderiv_comp_inv_apply hw.2 (hdu w hw),
      mul_one]
    exact (eval₂_mul_eq_norm_sq_mul (form := form) (u w⁻¹) (mfderiv 𝓘(ℝ, ℂ) I u w⁻¹)
      (-(w ^ 2)⁻¹)).symm
  obtain ⟨q, hq, hsmooth⟩ := exists_contMDiffOn_update_of_finite_area hω hJ (inv_pos.2 hR)
    hv hCRv hareav
  refine ⟨q, ?_, hsmooth⟩
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def] using hq.comp tendsto_inv₀_cobounded'

open Classical in
omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
private theorem onePoint_elim_eventuallyEq_invChart (u : ℂ → M) (q : M) :
    (fun x : OnePoint ℂ ↦ x.elim q u) =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)]
      Function.update (fun w ↦ u w⁻¹) 0 q ∘ OnePoint.invChart := by
  filter_upwards [OnePoint.invChart.open_source.mem_nhds
    (by simp [OnePoint.invChart_source])] with x hx
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    have hz : z ≠ 0 := fun h ↦ by simp [OnePoint.invChart_source, h] at hx
    simp [OnePoint.invChart_coe, hz]

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
private theorem onePoint_elim_eventuallyEq_affineChart (u : ℂ → M) (q : M) (z : ℂ) :
    (fun x : OnePoint ℂ ↦ x.elim q u) =ᶠ[𝓝 (z : OnePoint ℂ)] u ∘ OnePoint.affineChart := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty z)] with x hx
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe w => simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] in
private theorem contMDiffAt_and_mfderiv_of_onePoint_chart {x : OnePoint ℂ}
    {F : OnePoint ℂ → M} {v : ℂ → M}
    (hv : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ v (extChartAt 𝓘(ℝ, ℂ) x x))
    (heq : F =ᶠ[𝓝 x] v ∘ extChartAt 𝓘(ℝ, ℂ) x) :
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F x ∧ ∀ t : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) I F x t : E) = mfderiv 𝓘(ℝ, ℂ) I v (extChartAt 𝓘(ℝ, ℂ) x x) t := by
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) x) x :=
    contMDiffAt_extChartAt
  refine ⟨(hv.comp x hc).congr_of_eventuallyEq heq, fun t ↦ ?_⟩
  have hv' := (hv.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) x
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) := by
    simpa only [mfderiv_extChartAt_self] using (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := ((hv'.comp x hc').congr_of_eventuallyEq_abuse heq).mfderiv
  rw [h]
  rfl

open Classical in
/-- **Finite-area planes extend to the sphere.** A `C³` pseudoholomorphic plane in a compact
Hausdorff boundaryless symplectic manifold, for a smooth tame almost complex structure, with
finite symplectic area, has a limit `q` at infinity. Sending `∞` to `q` gives a smooth map on
the Riemann sphere which satisfies the Cauchy–Riemann equation in the preferred tangent
coordinate at every point, including `∞`. -/
theorem exists_contMDiff_onePoint_elim_of_finite_area
    (hω : form.IsSymplectic) (hJ : form.Tames J) {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 3 u)
    (hCR : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : Integrable (boundaryAreaDensity form u univ)) :
    ∃ q, Tendsto u (cocompact ℂ) (𝓝 q) ∧
      let F : OnePoint ℂ → M := fun x ↦ x.elim q u
      ContMDiff 𝓘(ℝ, ℂ) I ∞ F ∧
        ∀ x, mfderiv 𝓘(ℝ, ℂ) I F x Complex.I = J (F x) (mfderiv 𝓘(ℝ, ℂ) I F x (1 : ℂ)) := by
  obtain ⟨q, hq, hv, hvCR⟩ := exists_contMDiffOn_update_comp_inv_of_finite_area hω hJ
    one_pos hu.contMDiffOn (fun z _ ↦ hCR z) harea.integrableOn
  have hu' : ContMDiff 𝓘(ℝ, ℂ) I ∞ u := contMDiffOn_univ.1 <|
    contMDiffOn_of_mfderiv_apply_I_eq J isOpen_univ hu.contMDiffOn fun z _ ↦ hCR z
  let F : OnePoint ℂ → M := fun x ↦ x.elim q u
  suffices ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F x ∧
      mfderiv 𝓘(ℝ, ℂ) I F x Complex.I = J (F x) (mfderiv 𝓘(ℝ, ℂ) I F x (1 : ℂ)) from
    ⟨q, hq, fun x ↦ (this x).1, fun x ↦ (this x).2⟩
  intro x
  induction x using OnePoint.rec with
  | infty =>
    let v := Function.update (fun w ↦ u w⁻¹) 0 q
    have hchart : ⇑(extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)) = OnePoint.invChart := by
      simp [OnePoint.chartAt_infty]
    have h₀ : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ v 0 :=
      hv.contMDiffAt (ball_mem_nhds 0 (by norm_num))
    obtain ⟨hF, hD⟩ := contMDiffAt_and_mfderiv_of_onePoint_chart
      (x := (OnePoint.infty : OnePoint ℂ)) (F := F) (v := v)
      (by simpa [hchart] using h₀)
      (by simpa [hchart] using onePoint_elim_eventuallyEq_invChart u q)
    refine ⟨hF, ?_⟩
    have hval : F OnePoint.infty = v 0 := by simp [F, v]
    have h := hvCR 0 (mem_ball_self (by norm_num))
    rw [hchart, OnePoint.invChart_infty] at hD
    change (mfderiv 𝓘(ℝ, ℂ) I F OnePoint.infty Complex.I : E) =
      J (F OnePoint.infty) (mfderiv 𝓘(ℝ, ℂ) I F OnePoint.infty (1 : ℂ))
    rw [hD, hD, hval]
    exact h
  | coe z =>
    have hchart : ⇑(extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) = OnePoint.affineChart := by
      simp [OnePoint.chartAt_coe]
    obtain ⟨hF, hD⟩ := contMDiffAt_and_mfderiv_of_onePoint_chart
      (x := (z : OnePoint ℂ)) (F := F) (v := u)
      (by simpa [hchart] using hu'.contMDiffAt (x := z))
      (by simpa [hchart] using onePoint_elim_eventuallyEq_affineChart u q z)
    refine ⟨hF, ?_⟩
    rw [hchart, OnePoint.affineChart_coe] at hD
    rw [hD, hD]
    exact hCR z

end JainFirst
