module

public import JainFirst.Floer.DiscAnalysis
import JainFirst.Floer.MinimalDiscSimplicityConformalSection
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.LinearAlgebra.Complex.Module
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Area comparison for minimal holomorphic discs

A conformal lift of a full-measure open subset of a comparison curve's source accounts for
its area. An unused open piece containing a regular point of the original disc gives strict
inequality. This reduces minimal-area simplicity to finding one such comparison curve.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

private theorem uniqueMDiffOn_closedDisc : UniqueMDiffOn 𝓘(ℝ, ℂ) closedDisc :=
  (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩)).uniqueMDiffOn

private theorem closedDisc_mem_nhds {z : ℂ} (hz : z ∈ openDisc) : closedDisc ∈ 𝓝 z :=
  mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall

/-- A disc which is constant on the closed source has zero area. -/
theorem Disc.area_eq_zero_of_not_nonconstant (u : Disc I L) (hu : ¬ u.Nonconstant) :
    u.area form = 0 := by
  have hconst : EqOn u (fun _ ↦ u 0) closedDisc := by
    intro z hz
    by_contra hne
    exact hu ⟨⟨z, hz⟩, ⟨0, mem_closedBall_self zero_le_one⟩, hne⟩
  calc
    u.area form = ∫ z in closedDisc, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      simp only [boundaryAreaDensity, mfderivWithin_congr_of_mem hconst hz, mfderivWithin_const,
        ContinuousLinearMap.comp_zero]
      exact SmoothBundleForm.eval₂_zero_left form (u z) 0
    _ = 0 := by simp

private theorem continuousOn_areaDensity (u : Disc I L) :
    ContinuousOn (boundaryAreaDensity form u closedDisc) closedDisc := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc
  have hdir (c : ℂ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (u z) (D z c)) closedDisc := by
    let v (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
    have hv : Continuous v :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (u.smooth.continuousOn_tangentMapWithin (by simp) uniqueMDiffOn_closedDisc).comp
      hv.continuousOn (fun _ hz ↦ hz : MapsTo v closedDisc _)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun j ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] j)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (u.smooth.of_le (by simp)))
    (fun j ↦ by fin_cases j <;> exact contMDiffOn_zero_iff.2 (hdir _))
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun j ↦ by fin_cases j <;> rfl)

private theorem integrableOn_areaDensity (u : Disc I L) :
    IntegrableOn (boundaryAreaDensity form u closedDisc) closedDisc :=
  (continuousOn_areaDensity u).integrableOn_compact (isCompact_closedBall _ _)

private theorem areaDensity_pos_iff (u : Disc I L) (hu : u.IsHolomorphic J)
    (hJ : form.Tames J) {z : ℂ} (hz : z ∈ openDisc) :
    0 < boundaryAreaDensity form u closedDisc z ↔
      mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) ≠ 0 := by
  rw [boundaryAreaDensity, mfderivWithin_of_mem_nhds (closedDisc_mem_nhds hz), hu z hz]
  refine ⟨fun h hz₀ ↦ ?_, SmoothTwoForm.tames_iff.mp hJ _ _⟩
  simp only [hz₀, SmoothBundleForm.eval₂_zero_left, lt_self_iff_false] at h

private theorem areaDensity_nonneg (u : Disc I L) (hu : u.IsHolomorphic J)
    (hJ : form.Tames J) :
    0 ≤ᵐ[volume.restrict closedDisc] boundaryAreaDensity form u closedDisc := by
  have heq : (volume : Measure ℂ).restrict closedDisc = volume.restrict openDisc :=
    Measure.restrict_congr_set (ae_eq_set.2 ⟨by
      rw [closedDisc, openDisc, closedBall_sdiff_ball]
      exact volume.addHaar_sphere _ _, by rw [sdiff_eq_empty.mpr ball_subset_closedBall]; simp⟩)
  rw [heq]
  refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ ?_
  by_cases hz₀ : mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) = 0
  · rw [Pi.zero_apply, boundaryAreaDensity, mfderivWithin_of_mem_nhds (closedDisc_mem_nhds hz), hz₀,
      SmoothBundleForm.eval₂_zero_left]
  · exact ((areaDensity_pos_iff u hu hJ hz).2 hz₀).le

private theorem areaDensity_comp (u : Disc I L) {v : ℂ → M} {s t : Set ℂ} {f : ℂ → ℂ}
    (hs : IsOpen s) (hst : s ⊆ t) (hf : DifferentiableOn ℂ f s) (hmap : MapsTo f s openDisc)
    (heq : EqOn (u ∘ f) v s) {z : ℂ} (hz : z ∈ s) :
    boundaryAreaDensity form v t z =
      ‖deriv f z‖ ^ 2 • boundaryAreaDensity form u closedDisc (f z) := by
  have hzs := hs.mem_nhds hz
  have hfd := (hf z hz).differentiableAt hzs
  have hud := (u.smooth (f z) (ball_subset_closedBall (hmap hz))).contMDiffAt
    (closedDisc_mem_nhds (hmap hz))
  have hfd' := hfd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := mfderiv_comp z (hud.mdifferentiableAt (by simp))
    (hfd.restrictScalars ℝ).mdifferentiableAt
  have hmul (q : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z q = deriv f z * q := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f z q = _
    rw [hfd'.fderiv]
    exact mul_comm _ _
  have heqN : v =ᶠ[𝓝 z] u ∘ f := eventuallyEq_of_mem hzs heq.symm
  have hv (q : ℂ) : mfderivWithin 𝓘(ℝ, ℂ) I v t z q =
      mfderiv 𝓘(ℝ, ℂ) I u (f z) (deriv f z * q) := by
    rw [mfderivWithin_of_mem_nhds (mem_of_superset hzs hst), heqN.mfderiv_eq, hcomp]
    change mfderiv 𝓘(ℝ, ℂ) I u (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z q) = _
    rw [hmul q]
  let D : ℂ →L[ℝ] TangentSpace I (u (f z)) := mfderiv 𝓘(ℝ, ℂ) I u (f z)
  let a := deriv f z
  have hbase : v z = u (f z) := (heq hz).symm
  simp only [boundaryAreaDensity, hv, mul_one,
    mfderivWithin_of_mem_nhds (closedDisc_mem_nhds (hmap hz))]
  change form.eval₂ (v z) (D a) (D (a * Complex.I)) =
    ‖a‖ ^ 2 • form.eval₂ (u (f z)) (D (1 : ℂ)) (D Complex.I)
  rw [congrArg (fun x : M ↦ form.eval₂ x (D a) (D (a * Complex.I))) hbase]
  have hD : D a = a.re • D 1 + a.im • D Complex.I :=
    D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I a
  have hI : D (a * Complex.I) = (-a.im) • D 1 + a.re • D Complex.I := by
    simpa using D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I (a * Complex.I)
  rw [hI, hD]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [SmoothBundleForm.eval₂_swap form _ (D Complex.I) (D 1), Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- A conformal lift of a full-measure open subset of `t` identifies the area integral
on `t` with the area over the image of the lift in the original disc. -/
theorem Disc.integral_areaDensity_eq_of_conformal_lift (u : Disc I L)
    {v : ℂ → M} {s t : Set ℂ} {f : ℂ → ℂ} (hs : IsOpen s) (hst : s ⊆ t)
    (hfull : volume (t \ s) = 0) (hf : DifferentiableOn ℂ f s) (hinj : InjOn f s)
    (hmap : MapsTo f s openDisc) (heq : EqOn (u ∘ f) v s) :
    (∫ z in t, boundaryAreaDensity form v t z) =
      ∫ z in f '' s, boundaryAreaDensity form u closedDisc z := by
  have hrestrict : (volume : Measure ℂ).restrict t = volume.restrict s :=
    Measure.restrict_congr_set (ae_eq_set.2 ⟨hfull, by rw [sdiff_eq_empty.mpr hst]; simp⟩)
  rw [hrestrict, integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ (hf z hz).differentiableAt (hs.mem_nhds hz)) hs.measurableSet hinj]
  exact setIntegral_congr_fun hs.measurableSet fun _ hz ↦ areaDensity_comp u hs hst hf hmap heq hz

private theorem integral_areaDensity_pos_at (u : Disc I L) (hu : u.IsHolomorphic J)
    (hJ : form.Tames J) {W : Set ℂ} (hW : IsOpen W) (hWD : W ⊆ openDisc)
    {z : ℂ} (hz : z ∈ W) (hd : mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) ≠ 0) :
    0 < ∫ w in W, boundaryAreaDensity form u closedDisc w := by
  let a := boundaryAreaDensity form u closedDisc
  have hsub : W ⊆ closedDisc := hWD.trans ball_subset_closedBall
  have ha : ContinuousOn a W := (continuousOn_areaDensity u).mono hsub
  have hpos : 0 < a z := (areaDensity_pos_iff u hu hJ (hWD hz)).2 hd
  have hU : IsOpen (W ∩ a ⁻¹' Ioi 0) := ha.isOpen_inter_preimage hW isOpen_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((areaDensity_nonneg u hu hJ).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    ((integrableOn_areaDensity u).mono_set hsub)]
  refine (hU.measure_pos volume ⟨z, hz, hpos⟩).trans_le (measure_mono ?_)
  intro w hw
  exact ⟨ne_of_gt hw.2, hw.1⟩

/-- A lift whose image misses an open set containing a regular point has strictly less area
than the original holomorphic disc. -/
theorem Disc.area_lt_of_conformal_lift (u v : Disc I L) (hu : u.IsHolomorphic J)
    (hJ : form.Tames J) {s W : Set ℂ} {f : ℂ → ℂ} (hs : IsOpen s) (hst : s ⊆ closedDisc)
    (hfull : volume (closedDisc \ s) = 0) (hf : DifferentiableOn ℂ f s) (hinj : InjOn f s)
    (hmap : MapsTo f s openDisc) (heq : EqOn (u ∘ f) v s)
    (hW : IsOpen W) (hWD : W ⊆ openDisc) (hdisj : Disjoint (f '' s) W)
    {z : ℂ} (hz : z ∈ W) (hd : mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) ≠ 0) :
    v.area form < u.area form := by
  have hsub : W ⊆ closedDisc := hWD.trans ball_subset_closedBall
  have himage : f '' s ⊆ closedDisc \ W := by
    intro w hw
    exact ⟨ball_subset_closedBall (hmap.image_subset hw), disjoint_left.1 hdisj hw⟩
  have hint := integrableOn_areaDensity (form := form) u
  have hnonneg := areaDensity_nonneg u hu hJ
  rw [Disc.area, u.integral_areaDensity_eq_of_conformal_lift hs hst hfull hf hinj hmap heq]
  refine (setIntegral_mono_set (hint.mono_set sdiff_subset)
    (hnonneg.filter_mono (ae_mono (Measure.restrict_mono sdiff_subset le_rfl)))
    (Eventually.of_forall himage)).trans_lt ?_
  rw [setIntegral_sdiff hW.measurableSet hint hsub, ← Disc.area]
  exact sub_lt_self _ (integral_areaDensity_pos_at u hu hJ hW hWD hz hd)

/-- A lift of the affine chart of a sphere, up to a null set, bounds its area by the area
of the original holomorphic disc. -/
theorem HolomorphicSphere.area_le_of_conformal_lift (v : HolomorphicSphere J) (u : Disc I L)
    (hu : u.IsHolomorphic J) (hJ : form.Tames J) {s : Set ℂ} {f : ℂ → ℂ} (hs : IsOpen s)
    (hfull : volume sᶜ = 0) (hf : DifferentiableOn ℂ f s) (hinj : InjOn f s)
    (hmap : MapsTo f s openDisc)
    (heq : EqOn (u ∘ f) (fun z : ℂ ↦ v.val (z : OnePoint ℂ)) s) :
    v.area form ≤ u.area form := by
  rw [HolomorphicSphere.area, ← setIntegral_univ,
    u.integral_areaDensity_eq_of_conformal_lift hs (subset_univ s)
      (by rwa [← compl_eq_univ_sdiff]) hf hinj hmap heq]
  exact setIntegral_mono_set (integrableOn_areaDensity u) (areaDensity_nonneg u hu hJ)
    (Eventually.of_forall (hmap.image_subset.trans ball_subset_closedBall))

variable {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {hform : form.IsNondegenerate} {j : N → M}

private theorem measure_sdiff_zero_trans {S T U : Set ℂ}
    (hST : volume (S \ T) = 0) (hTU : volume (T \ U) = 0) : volume (S \ U) = 0 := by
  refine measure_mono_null (t := (S \ T) ∪ (T \ U)) ?_ (measure_union_null hST hTU)
  intro z hz
  by_cases hzT : z ∈ T
  · exact Or.inr ⟨hzT, hz.2⟩
  · exact Or.inl ⟨hz.1, hzT⟩

/-- Minimal-disc simplicity follows from extracting one comparison curve from a nonsimple
disc. The comparison curve is covered by regular preimages on a full-measure open subset of its
source. For a comparison disc, the covering region leaves an open piece with a regular point. -/
theorem minimalDiscSimplicity_of_regular_regions (hL : hform.IsLagrangianEmbedding I' j)
    (hregions : ∀ (J : SmoothAlmostComplexStructure I M), form.Compatible J →
      ∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → ¬u.val.Simple →
        (∃ (v : HolomorphicDisc I (range j) J) (U T W : Set ℂ) (p : ℂ → ℂ) (z : ℂ),
          v.val.Nonconstant ∧ IsOpen U ∧ U ⊆ openDisc ∧ IsOpen T ∧ T ⊆ closedDisc ∧
          volume (closedDisc \ T) = 0 ∧ DifferentiableOn ℂ p U ∧
          T ⊆ p '' {w ∈ U | deriv p w ≠ 0} ∧ EqOn (v.val ∘ p) u.val U ∧
          IsOpen W ∧ W ⊆ openDisc ∧ Disjoint U W ∧ z ∈ W ∧
          mfderiv 𝓘(ℝ, ℂ) I u.val z (1 : ℂ) ≠ 0) ∨
        (∃ (v : HolomorphicSphere J) (U T : Set ℂ) (p : ℂ → ℂ),
          (∃ x y, v.val x ≠ v.val y) ∧ IsOpen U ∧ U ⊆ openDisc ∧ IsOpen T ∧
          volume Tᶜ = 0 ∧ DifferentiableOn ℂ p U ∧
          T ⊆ p '' {w ∈ U | deriv p w ≠ 0} ∧
          EqOn (fun w : ℂ ↦ v.val (p w : OnePoint ℂ)) u.val U)) :
    MinimalDiscSimplicity hL := by
  intro J A hJ hA hdisc hsphere u harea
  by_contra hsimple
  have hnc : u.val.Nonconstant := by
    by_contra hnc
    exact hA.ne' (harea.symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc))
  rcases hregions J hJ u hnc hsimple with
    ⟨v, U, T, W, p, z, hv, hU, hUD, hT, hTD, hfull, hp, hreg, hfac, hW, hWD, hdisj, hz, hd⟩ |
    ⟨v, U, T, p, hv, hU, hUD, hT, hfull, hp, hreg, hfac⟩
  · obtain ⟨s, f, hs, hsT, hsnull, hf, hinj, hfU, hright⟩ :=
      exists_conformal_section_ae_of_regular_fibres hU hT hp hreg
    have heq : EqOn (u.val ∘ f) v.val s := fun _ hy ↦
      (hfac (hfU hy)).symm.trans (congrArg (v.val : ℂ → M) (hright hy))
    have hlt := u.val.area_lt_of_conformal_lift v.val u.property hJ.tames hs (hsT.trans hTD)
      (measure_sdiff_zero_trans hfull hsnull) hf hinj (fun _ hy ↦ hUD (hfU hy)) heq
      hW hWD (hdisj.mono_left hfU.image_subset) hz hd
    exact (hdisc v hv).not_gt (hlt.trans_eq harea)
  · obtain ⟨s, f, hs, _, hsnull, hf, hinj, hfU, hright⟩ :=
      exists_conformal_section_ae_of_regular_fibres hU hT hp hreg
    have hfull' : volume sᶜ = 0 := by
      rw [compl_eq_univ_sdiff] at hfull ⊢
      exact measure_sdiff_zero_trans hfull hsnull
    have heq : EqOn (u.val ∘ f) (fun w : ℂ ↦ v.val (w : OnePoint ℂ)) s := fun _ hy ↦
      (hfac (hfU hy)).symm.trans (congrArg (fun w : ℂ ↦ v.val (w : OnePoint ℂ)) (hright hy))
    have hle := v.area_le_of_conformal_lift u.val u.property hJ.tames hs hfull' hf hinj
      (fun _ hy ↦ hUD (hfU hy)) heq
    exact (hsphere v hv).not_ge (hle.trans_eq harea)

end JainFirst.Floer
