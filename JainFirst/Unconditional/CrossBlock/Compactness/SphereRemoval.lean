module

public import JainFirst.Floer.DiscAnalysis
public import JainFirst.CompactnessPunctureLimitSphere
public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
import all JainFirst.CompactnessPunctureLimitSphere
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Confined finite-area planes extend to the sphere

Package P2 of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). These are the copies of
`JainFirst/CompactnessPunctureLimitSphere.lean` and of
`StableExtraction.exists_holomorphicSphere_of_finite_area_plane`
(`JainFirst/StableExtractionSphere.lean`) for a target which need not be compact. The plane
takes its values in a compact set `K`, and a smooth topological embedding of the target in a
real normed space is given. The proofs are the compact-target proofs, with the confined
interior removal `exists_contMDiffOn_update_of_finite_area_confined` in place of the compact
one; the limit at infinity, hence every value of the sphere, lies in `K`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section Removal

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

open Classical in
/-- **Smooth removal at infinity, confined.** Copy of
`exists_contMDiffOn_update_comp_inv_of_finite_area` for a target which need not be compact: a
`C³` pseudoholomorphic map on the exterior of a disc, with finite symplectic area and values in a
compact set `K`, has a limit `q ∈ K` at infinity. The inverted map, filled by `q` at the origin,
is smooth on the inverted disc and satisfies the Cauchy–Riemann equation there. -/
theorem exists_contMDiffOn_update_comp_inv_of_finite_area_confined
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 R)ᶜ)
    (hCR : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (closedBall 0 R)ᶜ)
    (huK : MapsTo u (closedBall 0 R)ᶜ K) :
    ∃ q ∈ K, Tendsto u (cocompact ℂ) (𝓝 q) ∧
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
  have hvK : MapsTo (fun w ↦ u w⁻¹) (ball (0 : ℂ) R⁻¹ \ {0}) K := huK.comp hmaps
  obtain ⟨q, hqK, hq, hsmooth⟩ := exists_contMDiffOn_update_of_finite_area_confined hemb he hK
    hω hJ (inv_pos.2 hR) hv hCRv hareav hvK
  refine ⟨q, hqK, ?_, hsmooth⟩
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def] using hq.comp tendsto_inv₀_cobounded'

open Classical in
/-- **Finite-area planes extend to the sphere, confined.** Copy of
`exists_contMDiff_onePoint_elim_of_finite_area` for a target which need not be compact: a `C³`
pseudoholomorphic plane with finite symplectic area and values in a compact set `K` has a limit
`q ∈ K` at infinity. Sending `∞` to `q` gives a smooth map on the Riemann sphere which satisfies
the Cauchy–Riemann equation in the preferred tangent coordinate at every point, including `∞`. -/
theorem exists_contMDiff_onePoint_elim_of_finite_area_confined
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hJ : form.Tames J) {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 3 u)
    (hCR : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : Integrable (boundaryAreaDensity form u univ))
    (huK : ∀ z, u z ∈ K) :
    ∃ q ∈ K, Tendsto u (cocompact ℂ) (𝓝 q) ∧
      let F : OnePoint ℂ → M := fun x ↦ x.elim q u
      ContMDiff 𝓘(ℝ, ℂ) I ∞ F ∧
        ∀ x, mfderiv 𝓘(ℝ, ℂ) I F x Complex.I = J (F x) (mfderiv 𝓘(ℝ, ℂ) I F x (1 : ℂ)) := by
  obtain ⟨q, hqK, hq, hv, hvCR⟩ := exists_contMDiffOn_update_comp_inv_of_finite_area_confined
    hemb he hK hω hJ one_pos hu.contMDiffOn (fun z _ ↦ hCR z) harea.integrableOn
    (fun z _ ↦ huK z)
  have hu' : ContMDiff 𝓘(ℝ, ℂ) I ∞ u := contMDiffOn_univ.1 <|
    contMDiffOn_of_mfderiv_apply_I_eq J isOpen_univ hu.contMDiffOn fun z _ ↦ hCR z
  let F : OnePoint ℂ → M := fun x ↦ x.elim q u
  suffices ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F x ∧
      mfderiv 𝓘(ℝ, ℂ) I F x Complex.I = J (F x) (mfderiv 𝓘(ℝ, ℂ) I F x (1 : ℂ)) from
    ⟨q, hqK, hq, fun x ↦ (this x).1, fun x ↦ (this x).2⟩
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

end Removal

section Sphere

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- **Sphere components from confined finite-area planes.** Copy of
`StableExtraction.exists_holomorphicSphere_of_finite_area_plane` for a target which need not be
compact: a finite-area holomorphic plane with values in a compact set `K` extends to a smooth
holomorphic sphere in the Floer interface, with the same affine map and exactly the same area,
and every value of the sphere, including the value at `∞`, lies in `K`. -/
theorem exists_holomorphicSphere_of_finite_area_plane_confined
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hJ : form.Tames J) {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 3 u)
    (hcr : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : Integrable (boundaryAreaDensity form u univ))
    (huK : ∀ z, u z ∈ K) :
    ∃ s : Floer.HolomorphicSphere J,
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = u z) ∧
      s.area form = ∫ z : ℂ, boundaryAreaDensity form u univ z ∧
      Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      ∀ x, s.val x ∈ K := by
  obtain ⟨q, hqK, hq, hsmooth, -⟩ :=
    exists_contMDiff_onePoint_elim_of_finite_area_confined hemb he hK hω hJ hu hcr harea huK
  let v : OnePoint ℂ → M := fun x ↦ x.elim q u
  have hveq : (fun z : ℂ ↦ v (z : OnePoint ℂ)) = u := rfl
  let s : Floer.HolomorphicSphere J := ⟨v, hsmooth, by
    change ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ v (w : OnePoint ℂ)) z Complex.I =
      J (v (z : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ v (w : OnePoint ℂ)) z (1 : ℂ))
    rw [hveq]
    exact hcr⟩
  refine ⟨s, fun _ ↦ rfl, ?_, hq, ?_⟩
  · change (∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ v (w : OnePoint ℂ)) univ z) = _
    rw [hveq]
  · intro x
    induction x using OnePoint.rec with
    | infty => exact hqK
    | coe z => exact huK z

end Sphere

end JainFirst.Unconditional.CrossBlock.Confined
