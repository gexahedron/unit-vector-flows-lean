module

public import JainFirst.CompactnessG3aPlanes
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.FiberBundle.Separation

/-!
# The compact-family disc and sphere area gap

The Cayley transform preserves symplectic area and the equation with within-derivatives.
The area on the disc thus has the same lower bound as the area on the complete half-plane.
For a smooth sphere, inversion gives integrability of the area density near infinity.
Sequential compactness then gives a positive gap for the whole parameter family.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

private def cayley (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

private theorem uniqueDiffOn_unitDisc : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)

private theorem contDiffAt_cayley {z : ℂ} (hz : z ∈ boundaryHalfPlane) :
    ContDiffAt ℝ ∞ cayley z := by
  have h : AnalyticAt ℂ cayley z := (analyticAt_id.sub analyticAt_const).div
    (analyticAt_id.add analyticAt_const) (add_I_ne_zero_of_im_nonneg hz)
  exact (h.restrictScalars (𝕜 := ℝ)).contDiffAt

private theorem differentiableAt_cayley {z : ℂ} (hz : z ∈ boundaryHalfPlane) :
    DifferentiableAt ℂ cayley z := by
  exact (differentiableAt_id.sub (differentiableAt_const _)).div
    (differentiableAt_id.add (differentiableAt_const _)) (add_I_ne_zero_of_im_nonneg hz)

private theorem mfderivWithin_complex_apply {f : ℂ → ℂ} {T : Set ℂ} {z : ℂ}
    (hT : UniqueDiffWithinAt ℝ T z) (hf : DifferentiableAt ℂ f z) (q : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f T z q = deriv f z * q := by
  have hd := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have he := hd.hasFDerivWithinAt.fderivWithin hT
  have hm : (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f T z q : ℂ) =
      fderivWithin ℝ f T z q := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [hm, he]
  change q * deriv f z = deriv f z * q
  exact mul_comm _ _

private theorem map_complex_basis
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (D : ℂ →L[ℝ] V) (a : ℂ) :
    D a = a.re • D 1 + a.im • D Complex.I :=
  D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I a

private theorem map_complex_basis_mul_I
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (D : ℂ →L[ℝ] V) (a : ℂ) :
    D (a * Complex.I) = (-a.im) • D 1 + a.re • D Complex.I := by
  rw [map_complex_basis]
  simp

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem mfderivWithin_comp_complex_apply {u : ℂ → M} {g : ℂ → ℂ}
    {T S : Set ℂ} {z : ℂ} (hT : UniqueDiffWithinAt ℝ T z) (hmap : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S (g z)) (q : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ g) T z q =
      mfderivWithin 𝓘(ℝ, ℂ) I u S (g z) (deriv g z * q) := by
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z := (hg.restrictScalars ℝ).mdifferentiableAt
  have h := mfderivWithin_comp z hu hg'.mdifferentiableWithinAt hmap hT.uniqueMDiffWithinAt
  exact (DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ, ℂ) z from q)).trans (by
    rw [ContinuousLinearMap.comp_apply, mfderivWithin_complex_apply hT hg q])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem areaDensity_comp_complex (form : SmoothTwoForm I M) {u : ℂ → M} {g : ℂ → ℂ}
    {T S : Set ℂ} {z : ℂ} (hT : UniqueDiffWithinAt ℝ T z) (hmap : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S (g z)) :
    boundaryAreaDensity form (u ∘ g) T z =
      ‖deriv g z‖ ^ 2 • boundaryAreaDensity form u S (g z) := by
  let D : ℂ →L[ℝ] TangentSpace I (u (g z)) := mfderivWithin 𝓘(ℝ, ℂ) I u S (g z)
  let a := deriv g z
  simp only [boundaryAreaDensity, mfderivWithin_comp_complex_apply hT hmap hg hu, mul_one]
  change form.eval₂ (u (g z)) (D a) (D (a * Complex.I)) =
    ‖a‖ ^ 2 • form.eval₂ (u (g z)) (D 1) (D Complex.I)
  rw [map_complex_basis_mul_I D a, map_complex_basis D a]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [SmoothBundleForm.eval₂_swap form _ (D Complex.I) (D 1), Complex.sq_norm,
    Complex.normSq_apply]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem contMDiffOn_tangent_direction {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S) (c : ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z c)) S := by
  let v (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
  have hc : Continuous v := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact contMDiffOn_zero_iff.2 ((hu.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).comp
    hc.continuousOn (fun z hz ↦ hz : MapsTo v S _))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem continuousOn_areaDensity (form : SmoothTwoForm I M)
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S) :
    ContinuousOn (boundaryAreaDensity form u S) S := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u S
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun j ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] j)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (hu.of_le zero_le_one))
    (fun j ↦ by fin_cases j <;> exact contMDiffOn_tangent_direction hS hu _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun j ↦ by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem cr_on_closedDisc_of_interior (J : SmoothAlmostComplexStructure I M)
    {u : ℂ → M} (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (closedBall 0 1))
    (hCR : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) :
    ∀ z ∈ closedBall (0 : ℂ) 1, mfderivWithin 𝓘(ℝ, ℂ) I u (closedBall 0 1) z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u (closedBall 0 1) z (1 : ℂ)) := by
  let S := closedBall (0 : ℂ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_unitDisc
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u S
  let v (z : ℂ) := TotalSpace.mk' E (u z) (D z Complex.I)
  let w (z : ℂ) := TotalSpace.mk' E (u z) (J (u z) (D z (1 : ℂ)))
  have hv : ContinuousOn v S := (contMDiffOn_tangent_direction hS hu Complex.I).continuousOn
  have hJ := (J.toEndomorphism.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
    (hu.of_le zero_le_one)
  have hw : ContinuousOn w S :=
    (hJ.clm_bundle_apply (contMDiffOn_tangent_direction hS hu (1 : ℂ))).continuousOn
  have hEq : EqOn v w (ball (0 : ℂ) 1) := by
    intro z hz
    have h := hCR z hz
    have hd : D z = mfderiv 𝓘(ℝ, ℂ) I u z :=
      mfderivWithin_of_mem_nhds
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    change TotalSpace.mk' E (u z) (D z Complex.I) =
      TotalSpace.mk' E (u z) (J (u z) (D z (1 : ℂ)))
    rw [hd, h]
  have hEq' := hEq.of_subset_closure hv hw ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])
  intro z hz
  exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) (hEq' hz)

private theorem exists_eventually_pos_disc_area_gap
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p)) {hω : form.IsNondegenerate}
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : ℂ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) (range i) →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z := by
  obtain ⟨ε, hε, hgap⟩ := exists_eventually_pos_halfPlane_area_gap hJ hL hconv
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hgap] with p hgap
  intro u hu hCRi huL hnc
  have hCR := cr_on_closedDisc_of_interior (J p) (hu.of_le (by norm_num)) hCRi
  let S := closedBall (0 : ℂ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_unitDisc
  have hint := (continuousOn_areaDensity form hS (hu.of_le (by norm_num))).integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : ℂ) 1)
  let T := boundaryHalfPlane
  let v := u ∘ cayley
  have hT : MeasurableSet T := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hbij : BijOn cayley T (S \ {1}) := bijOn_sub_I_div_add_I_im_nonneg
  have hmaps : MapsTo cayley T S := hbij.mapsTo.mono_right sdiff_subset
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 cayley T :=
    contMDiffOn_iff_contDiffOn.mpr fun z hz ↦
      ((contDiffAt_cayley hz).of_le (by simp)).contDiffWithinAt
  have hv := hu.comp hc hmaps
  have hD (z : ℂ) (hz : z ∈ T) (q : ℂ) :
      mfderivWithin 𝓘(ℝ, ℂ) I v T z q =
        mfderivWithin 𝓘(ℝ, ℂ) I u S (cayley z) (deriv cayley z * q) := by
    exact mfderivWithin_comp_complex_apply (uniqueDiffOn_setOfPred_le_im 0 z hz) hmaps
      (differentiableAt_cayley hz) (hu.mdifferentiableOn (by norm_num) _ (hmaps hz)) q
  have hvCR (z : ℂ) (hz : z ∈ T) :
      mfderivWithin 𝓘(ℝ, ℂ) I v T z Complex.I =
        J p (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v T z (1 : ℂ)) := by
    let D : ℂ →L[ℝ] TangentSpace I (u (cayley z)) := mfderivWithin 𝓘(ℝ, ℂ) I u S (cayley z)
    let A := (J p).toEndomorphism (u (cayley z))
    let a := deriv cayley z
    have hCR' : D Complex.I = A (D 1) := hCR _ (hmaps hz)
    have hAA (w : TangentSpace I (u (cayley z))) : A (A w) = -w := (J p).apply_apply _ w
    rw [hD z hz, hD z hz, mul_one]
    change D (a * Complex.I) = A (D a)
    exact D.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hCR' hAA a
  have ha (z : ℂ) (hz : z ∈ T) : boundaryAreaDensity form v T z =
      ‖deriv cayley z‖ ^ 2 • boundaryAreaDensity form u S (cayley z) := by
    exact areaDensity_comp_complex form (uniqueDiffOn_setOfPred_le_im 0 z hz) hmaps
      (differentiableAt_cayley hz) (hu.mdifferentiableOn (by norm_num) _ (hmaps hz))
  have hint' : IntegrableOn (boundaryAreaDensity form v T) T := by
    apply (integrableOn_congr_fun ha hT).2
    apply (integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun z hz ↦ differentiableAt_cayley hz) hT hbij.injOn _).1
    rw [hbij.image_eq]
    exact hint.mono_set sdiff_subset
  have hvL (z : ℂ) (hz : z.im = 0) : v z ∈ range i := by
    have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    apply huL
    rw [mem_sphere_zero_iff_norm, hz']
    simp [cayley]
  have hvnc : ¬ ∃ x, EqOn v (fun _ ↦ x) T := by
    rintro ⟨x, hx⟩
    apply hnc
    refine ⟨x, ?_⟩
    have hb : EqOn u (fun _ ↦ x) (ball (0 : ℂ) 1) := by
      intro w hw
      have h1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn ⟨ball_subset_closedBall hw, h1⟩
      exact hx hz
    exact hb.of_subset_closure hu.continuousOn continuousOn_const ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
  have harea := integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ differentiableAt_cayley hz) hT hbij.injOn (boundaryAreaDensity form u S)
  rw [hbij.image_eq, ← setIntegral_congr_fun hT ha] at harea
  have hrestrict : (volume : Measure ℂ).restrict (S \ {1}) = volume.restrict S := by
    apply Measure.restrict_congr_set
    have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ ({1} : Set ℂ) :=
      ae_iff.2 (by
        simp only [not_not]
        change (volume : Measure ℂ) ({1} : Set ℂ) = 0
        exact measure_singleton _)
    filter_upwards [hnull] with z hz
    simp [hz]
  exact (hgap hv hvCR hvL hint' hvnc).trans_eq (harea.symm.trans (by rw [hrestrict]))

private theorem exists_eventually_pos_sphere_area_gap_of_smooth_charts
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : OnePoint ℂ → M⦄, Continuous u →
      let v : ℂ → M := fun z ↦ u z
      let w := Function.update (fun z : ℂ ↦ u (z⁻¹ : ℂ)) 0 (u OnePoint.infty)
      ContMDiff 𝓘(ℝ, ℂ) I 3 v →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 w (closedBall 0 1) →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I v z Complex.I = J p (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))) →
      (¬ ∃ x, ∀ z, u z = x) →
      ε ≤ ∫ z, boundaryAreaDensity form v univ z := by
  obtain ⟨ε, hε, hgap⟩ := exists_eventually_pos_plane_area_gap hJ hconv
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hgap] with p hgap
  intro u hu v w hv hw hCR hn
  have hnc : ¬ ∃ x, EqOn v (fun _ ↦ x) univ := by
    rintro ⟨x, hx⟩
    exact hn ⟨x, fun z ↦ OnePoint.denseRange_coe.induction_on z
      (isClosed_singleton.preimage hu) (fun w ↦ hx (mem_univ w))⟩
  refine hgap hv hCR ?_ hnc
  let D := closedBall (0 : ℂ) 1
  let T := ball (0 : ℂ) 1 \ {0}
  let g (z : ℂ) := z⁻¹
  have hT : IsOpen T := isOpen_ball.sdiff isClosed_singleton
  have hTD : T ⊆ D := sdiff_subset.trans ball_subset_closedBall
  have hg (z : ℂ) (hz : z ∈ T) : DifferentiableAt ℂ g z := differentiableAt_inv hz.2
  have hginj : InjOn g T := fun _ _ _ _ hz ↦ inv_injective hz
  have himage : g '' T = Dᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 (show z ≠ 0 from hz.2)
      intro h
      have h₁ := mem_closedBall_zero_iff.mp h
      rw [show g z = z⁻¹ from rfl, norm_inv, inv_le_one₀ hn] at h₁
      exact (not_le_of_gt (mem_ball_zero_iff.mp hz.1)) h₁
    · intro z hz
      have hz₁ : 1 < ‖z‖ := not_le.mp fun h ↦ hz (mem_closedBall_zero_iff.2 h)
      have hz₀ : z ≠ 0 := by rintro rfl; norm_num at hz₁
      refine ⟨z⁻¹, ⟨mem_ball_zero_iff.2 ?_, inv_ne_zero hz₀⟩, inv_inv _⟩
      simpa only [norm_inv] using inv_lt_one_of_one_lt₀ hz₁
  let a := boundaryAreaDensity form v univ
  let b := boundaryAreaDensity form w D
  have ha : IntegrableOn a D :=
    ((continuousOn_areaDensity form uniqueDiffOn_univ
      (hv.of_le (by norm_num)).contMDiffOn).mono (subset_univ D)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_unitDisc
  have hb : IntegrableOn b T :=
    (continuousOn_areaDensity form hD (hw.of_le (by norm_num))).integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set hTD
  have hwg : EqOn w (v ∘ g) T := fun z hz ↦ Function.update_of_ne (show z ≠ 0 from hz.2) _ _
  have heq (z : ℂ) (hz : z ∈ T) : b z = ‖deriv g z‖ ^ 2 • a (g z) := by
    have hm (q : ℂ) : mfderivWithin 𝓘(ℝ, ℂ) I w D z q =
        mfderivWithin 𝓘(ℝ, ℂ) I (v ∘ g) T z q := by
      have hWD : mfderivWithin 𝓘(ℝ, ℂ) I w D z = mfderiv 𝓘(ℝ, ℂ) I w z :=
        mfderivWithin_of_mem_nhds (mem_of_superset (hT.mem_nhds hz) hTD)
      have hWT : mfderivWithin 𝓘(ℝ, ℂ) I w T z = mfderiv 𝓘(ℝ, ℂ) I w z :=
        mfderivWithin_of_mem_nhds (hT.mem_nhds hz)
      rw [hWD, ← hWT, mfderivWithin_congr_of_mem hwg hz]
      rfl
    have he := areaDensity_comp_complex form (hT.uniqueDiffOn z hz) (mapsTo_univ _ _) (hg z hz)
      ((hv.mdifferentiable (by norm_num) (g z)).mdifferentiableWithinAt)
    exact (show b z = boundaryAreaDensity form (v ∘ g) T z from by
      simp only [b, boundaryAreaDensity, hm]
      let D' := mfderivWithin 𝓘(ℝ, ℂ) I (v ∘ g) T z
      exact congrArg (fun m : M ↦ form.eval₂ m (D' (1 : ℂ)) (D' Complex.I)) (hwg hz)).trans he
  have ha' : IntegrableOn a Dᶜ := by
    rw [← himage, integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hg hT.measurableSet hginj]
    exact (integrableOn_congr_fun heq hT.measurableSet).1 hb
  simpa only [union_compl_self, integrableOn_univ] using ha.union ha'

private theorem mfderiv_onePoint_coe_apply (z q : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ)) z q = q := by
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (fun w : ℂ ↦ (w : OnePoint ℂ)) := by
    simpa using (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ
  have hd := (hc z).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (fun w : ℂ ↦ (w : OnePoint ℂ)) = id := by
    funext w
    simp [mfld_simps, OnePoint.chartAt_coe]
  have h := DFunLike.congr_fun hd.mfderiv_abuse (show TangentSpace 𝓘(ℝ, ℂ) z from q)
  have hq : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z
      (fun w : ℂ ↦ (w : OnePoint ℂ))) (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) z z) q = q := by
    simp only [hw, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id,
      ContinuousLinearMap.id_apply]
  exact h.trans hq

private theorem exists_eventually_pos_sphere_area_gap_of_contMDiff
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : OnePoint ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
        J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      (¬ ∃ x, ∀ z, u z = x) →
      ε ≤ ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u w) univ z := by
  obtain ⟨ε, hε, hgap⟩ := exists_eventually_pos_sphere_area_gap_of_smooth_charts hJ hconv
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hgap] with p hgap
  intro u hu hCR hnc
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (fun w : ℂ ↦ (w : OnePoint ℂ)) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hi : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  refine hgap hu.continuous (hu.comp hc) ((hu.comp hi).contMDiffOn.congr ?_) ?_ hnc
  · intro w _
    by_cases hw : w = 0
    · simp [hw]
    · simp [Function.comp_apply, Function.update_of_ne hw, OnePoint.invChart_symm_of_ne_zero hw]
  · intro z
    have hd := mfderiv_comp z (hu.mdifferentiable (by norm_num) (z : OnePoint ℂ))
      (hc.mdifferentiable (by norm_num) z)
    change mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u w) z = _ at hd
    have hdq (q : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u w) z q =
        mfderiv 𝓘(ℝ, ℂ) I u (z : OnePoint ℂ) q :=
      (DFunLike.congr_fun hd (show TangentSpace 𝓘(ℝ, ℂ) z from q)).trans
        (congrArg (mfderiv 𝓘(ℝ, ℂ) I u (z : OnePoint ℂ)) (mfderiv_onePoint_coe_apply z q))
    exact (hdq Complex.I).trans ((hCR (z : OnePoint ℂ)).trans
      (congrArg (J p (u (z : OnePoint ℂ))) (hdq 1).symm))

/-- One positive area bound applies on a tail of a converging tame family to all nonconstant
discs with boundary on the compact Lagrangian and to all nonconstant spheres. -/
theorem exists_eventually_pos_disc_and_sphere_area_gap
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    {i : N → M} {hω : form.IsNondegenerate}
    (hJ : ∀ p, form.Tames (J p)) (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      (∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        MapsTo u (sphere 0 1) (range i) →
        (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
        ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z) ∧
      ∀ ⦃u : OnePoint ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
        (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        (¬ ∃ x, ∀ z, u z = x) →
        ε ≤ ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u w) univ z := by
  obtain ⟨a, ha, hdisc⟩ := exists_eventually_pos_disc_area_gap hJ hL hconv
  obtain ⟨b, hb, hsphere⟩ := exists_eventually_pos_sphere_area_gap_of_contMDiff hJ hconv
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [hdisc, hsphere] with p hdisc hsphere
  exact ⟨fun _ hu hCR hbd hnc ↦ (min_le_left a b).trans (hdisc hu hCR hbd hnc),
    fun _ hu hCR hnc ↦ (min_le_right a b).trans (hsphere hu hCR hnc)⟩

/-- A sequentially compact family of tame structures with continuous spatial three-jets in the
preferred charts has a common positive symplectic area gap for nonconstant discs and spheres.
Disc maps are `C³` on the closed unit disc and solve the equation on the interior. Sphere maps
are `C³` on `OnePoint ℂ`, with area computed in the affine chart. -/
theorem exists_pos_disc_and_sphere_area_gap_of_seqCompact_family
    {P : Type*} [TopologicalSpace P] {C : Set P}
    {form : SmoothTwoForm I M} {J : P → SmoothAlmostComplexStructure I M}
    {i : N → M} {hω : form.IsNondegenerate}
    (hC : IsSeqCompact C) (hJ : ∀ p ∈ C, form.Tames (J p))
    (hL : hω.IsLagrangianEmbedding I' i)
    (hjets : ∀ x : M, ∀ k ≤ 3,
      ContinuousOn (fun q : P × E ↦ iteratedFDeriv ℝ k ((J q.1).inChart x) q.2)
        (C ×ˢ (extChartAt I x).target)) :
    ∃ ε > 0, ∀ p ∈ C,
      (∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        MapsTo u (sphere 0 1) (range i) →
        (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
        ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z) ∧
      ∀ ⦃u : OnePoint ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
        (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        (¬ ∃ x, ∀ z, u z = x) →
        ε ≤ ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u w) univ z := by
  let gap (ε : ℝ) (p : P) : Prop :=
      (∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        MapsTo u (sphere 0 1) (range i) →
        (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
        ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z) ∧
      ∀ ⦃u : OnePoint ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
        (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        (¬ ∃ x, ∀ z, u z = x) →
        ε ≤ ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u w) univ z
  change ∃ ε > 0, ∀ p ∈ C, gap ε p
  by_contra hn
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hbad (n : ℕ) : ∃ p ∈ C, ¬ gap (a n) p := by
    by_contra h
    apply hn
    refine ⟨a n, by dsimp [a]; positivity, fun p hp ↦ ?_⟩
    by_contra hp'
    exact h ⟨p, hp, hp'⟩
  choose p hp hgap using hbad
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := hC hp
  let s (q : OnePoint ℕ) := q.elim p₀ (p ∘ φ)
  have hs : Continuous s := (OnePoint.continuous_iff_from_nat s).2 (by
    simpa [s, Function.comp_def] using hlim)
  have hsC (q : OnePoint ℕ) : s q ∈ C := by
    cases q with
    | infty => simpa [s] using hp₀
    | coe n => simpa [s] using hp (φ n)
  have hconv (x : M) (z : E) (hz : z ∈ (extChartAt I x).target) :
      TendstoContDiffAt ℝ 3 (fun q ↦ (J (s q)).inChart x) ((J (s OnePoint.infty)).inChart x)
        (𝓝 OnePoint.infty) z := by
    rw [tendstoContDiffAt_iff]
    intro k hk
    let f (q : OnePoint ℕ × E) := (s q.1, q.2)
    have hf : Continuous f := (hs.comp continuous_fst).prodMk continuous_snd
    have hcont := (hjets x k hk).comp hf.continuousOn
      (show MapsTo f (univ ×ˢ (extChartAt I x).target) (C ×ˢ (extChartAt I x).target) from
        fun q hq ↦ ⟨hsC q.1, hq.2⟩)
    have hneigh : (univ : Set (OnePoint ℕ)) ×ˢ (extChartAt I x).target ∈
        𝓝 ((OnePoint.infty : OnePoint ℕ), z) :=
      (isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ _, hz⟩
    have h := (hcont.continuousAt hneigh).tendsto
    rw [nhds_prod_eq] at h
    exact h
  obtain ⟨ε, hε, hev⟩ := exists_eventually_pos_disc_and_sphere_area_gap
    (J := J ∘ s) (fun q ↦ hJ _ (hsC q)) hL hconv
  have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat id).1 continuous_id
  have hεn : ∀ᶠ n in atTop, a (φ n) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (Iio_mem_nhds hε)
  obtain ⟨n, hnε, hd, hsphere⟩ := (hεn.and (hnat.eventually hev)).exists
  exact hgap (φ n) ⟨fun u hu hc hb hnc ↦ hnε.le.trans (hd hu hc hb hnc),
    fun u hu hc hnc ↦ hnε.le.trans (hsphere hu hc hnc)⟩

/-- A compact parameter set in a first-countable space gives the uniform disc and sphere
area gap under the spatial three-jet continuity condition. -/
theorem exists_pos_disc_and_sphere_area_gap_of_compact_family
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] {C : Set P}
    {form : SmoothTwoForm I M} {J : P → SmoothAlmostComplexStructure I M}
    {i : N → M} {hω : form.IsNondegenerate}
    (hC : IsCompact C) (hJ : ∀ p ∈ C, form.Tames (J p))
    (hL : hω.IsLagrangianEmbedding I' i)
    (hjets : ∀ x : M, ∀ k ≤ 3,
      ContinuousOn (fun q : P × E ↦ iteratedFDeriv ℝ k ((J q.1).inChart x) q.2)
        (C ×ˢ (extChartAt I x).target)) :
    ∃ ε > 0, ∀ p ∈ C,
      (∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        MapsTo u (sphere 0 1) (range i) →
        (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
        ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z) ∧
      ∀ ⦃u : OnePoint ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
        (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
          J p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
        (¬ ∃ x, ∀ z, u z = x) →
        ε ≤ ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u w) univ z :=
  exists_pos_disc_and_sphere_area_gap_of_seqCompact_family hC.isSeqCompact hJ hL hjets

end JainFirst
