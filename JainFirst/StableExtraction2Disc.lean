module

public import JainFirst.StableExtraction2HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Disc bubbles from finite-area half-planes

The inverse Cayley transform identifies the closed disc minus `1` with the closed
upper half-plane. The smooth filling at infinity supplies the value and smoothness
at `1`. The resulting disc has exactly the original half-plane area.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

private def inverseCayley (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)

private def infinityChart (z : ℂ) : ℂ := Complex.I * (1 - z) / (1 + z)

private theorem inverseCayley_mapsTo :
    MapsTo inverseCayley Floer.closedDisc boundaryHalfPlane := by
  intro z hz
  by_cases hz₁ : z = 1
  · simp [inverseCayley, hz₁, boundaryHalfPlane]
  · exact bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, hz₁⟩

private theorem infinityChart_mapsTo :
    MapsTo infinityChart Floer.closedDisc boundaryHalfPlane := by
  intro z hz
  exact im_I_mul_sub_div_add_nonneg (by simpa using mem_closedBall_zero_iff.1 hz)

private theorem inverseCayley_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ inverseCayley z := by
  have h : ContDiffAt ℂ ∞ inverseCayley z :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 hz.symm)
  exact h.restrict_scalars ℝ

private theorem infinityChart_contDiffAt {z : ℂ} (hz : 1 + z ≠ 0) :
    ContDiffAt ℝ ∞ infinityChart z :=
  (contDiffAt_I_mul_sub_div_add 1 hz).restrict_scalars ℝ

private theorem inversion_infinityChart {z : ℂ} (hz₁ : z ≠ 1) (hz₂ : 1 + z ≠ 0) :
    halfPlaneInversion (infinityChart z) = inverseCayley z := by
  unfold halfPlaneInversion infinityChart inverseCayley
  have h₁ : 1 - z ≠ 0 := sub_ne_zero.2 hz₁.symm
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  simp [Complex.I_sq]

private theorem infinityChart_ne_zero {z : ℂ} (hz₁ : z ≠ 1) (hz₂ : 1 + z ≠ 0) :
    infinityChart z ≠ 0 :=
  div_ne_zero (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 hz₁.symm)) hz₂

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {j : N → M}

/-- A smooth finite-area holomorphic half-plane with compact Lagrangian boundary
extends to a smooth holomorphic disc. Its area is unchanged, and its restriction
through the Cayley transform is the original map. -/
theorem exists_holomorphicDisc_of_finite_area_halfPlane
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' j) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u boundaryHalfPlane)
    (hcr : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (hub : ∀ z : ℂ, z.im = 0 → u z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane) :
    ∃ d : Floer.HolomorphicDisc I (range j) J,
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = u z) ∧
      d.val.area form = ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z ∧
      ((∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, u x ≠ u y) → d.val.Nonconstant) := by
  classical
  obtain ⟨q, hq, r, hr, hfill, -⟩ := exists_smooth_halfPlane_filling_at_infinity
    hω hclosed hJ hL (hu.of_le (by norm_num)) hcr hub harea
  let g := Function.update (u ∘ halfPlaneInversion) 0 q
  let v := Function.update (u ∘ inverseCayley) 1 q
  have hv (z : ℂ) (hz : z ≠ 1) : v z = u (inverseCayley z) :=
    Function.update_of_ne hz _ _
  have hnear (z : ℂ) (hz : z ≠ 1) :
      v =ᶠ[𝓝[Floer.closedDisc] z] u ∘ inverseCayley := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hw
    exact hv w hw
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v Floer.closedDisc := by
    intro z hz
    by_cases hz₁ : z = 1
    · subst z
      have hχ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ infinityChart 1 :=
        (infinityChart_contDiffAt (by norm_num : (1 : ℂ) + 1 ≠ 0)).contMDiffAt
      have hχ₀ : infinityChart 1 = 0 := by simp [infinityChart]
      have hn : ∀ᶠ z in 𝓝[Floer.closedDisc] 1,
          infinityChart z ∈ ball (0 : ℂ) r ∧ 1 + z ≠ 0 := by
        have hlim := hχ.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Floer.closedDisc] (1 : ℂ) ≤ 𝓝 1)
        rw [hχ₀] at hlim
        have hne : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 1 + z ≠ 0 :=
          ((continuous_const.add continuous_id).continuousAt :
            ContinuousAt (fun z : ℂ ↦ 1 + z) 1).eventually
              (isOpen_compl_singleton.mem_nhds (by norm_num))
        exact (hlim.eventually (ball_mem_nhds 0 hr)).and
          (nhdsWithin_le_nhds hne)
      let T := Floer.closedDisc ∩ {z | infinityChart z ∈ ball (0 : ℂ) r ∧ 1 + z ≠ 0}
      have hT : T ∈ 𝓝[Floer.closedDisc] (1 : ℂ) := inter_mem self_mem_nhdsWithin hn
      have hmap : MapsTo infinityChart T (boundaryHalfPlane ∩ ball 0 r) :=
        fun z hz ↦ ⟨infinityChart_mapsTo hz.1, hz.2.1⟩
      have hg : ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ g (boundaryHalfPlane ∩ ball 0 r)
          (infinityChart 1) := by
        simpa only [hχ₀] using hfill 0 ⟨by simp [boundaryHalfPlane], mem_ball_self hr⟩
      have hc : ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ (g ∘ infinityChart) T 1 :=
        hg.comp 1 hχ.contMDiffWithinAt hmap
      have heq : EqOn v (g ∘ infinityChart) T := by
        intro z hz
        by_cases hz₁ : z = 1
        · simp [v, g, hz₁, infinityChart]
        · rw [hv z hz₁, comp_apply, show g (infinityChart z) =
              u (halfPlaneInversion (infinityChart z)) from
            Function.update_of_ne (infinityChart_ne_zero hz₁ hz.2.2) _ _,
            inversion_infinityChart hz₁ hz.2.2]
      exact (hc.congr_of_eventuallyEq_of_mem
        (eventually_nhdsWithin_of_forall fun z hz ↦ heq hz)
        (by simp [T, infinityChart, hr])).mono_of_mem_nhdsWithin hT
    · have hc : ContMDiffWithinAt 𝓘(ℝ, ℂ) I ∞ (u ∘ inverseCayley)
          Floer.closedDisc z :=
        (hu _ (inverseCayley_mapsTo hz)).comp z
          (inverseCayley_contDiffAt hz₁).contMDiffAt.contMDiffWithinAt inverseCayley_mapsTo
      exact hc.congr_of_eventuallyEq_of_mem (hnear z hz₁) hz
  have hboundary : MapsTo v Floer.discBoundary (range j) := by
    intro z hz
    by_cases hz₁ : z = 1
    · simpa [v, hz₁] using hq
    · rw [hv z hz₁]
      apply hub
      have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have heq : inverseCayley z = Complex.I * ((1 : ℂ) - (-z)) / (1 + (-z)) := by
        simp [inverseCayley, sub_eq_add_neg]
      rw [heq, im_I_mul_sub_div_add]
      simp [Complex.normSq_eq_norm_sq, hn]
  let d₀ : Floer.Disc I (range j) := ⟨v, hsmooth, hboundary⟩
  have huniq : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  have hD (z : ℂ) (hz : z ∈ Floer.closedDisc) (hz₁ : z ≠ 1) :
      mfderivWithin 𝓘(ℝ, ℂ) I v Floer.closedDisc z =
        mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ inverseCayley) Floer.closedDisc z :=
    (hnear z hz₁).mfderivWithin_eq_of_mem hz
  have hhol : d₀.IsHolomorphic J := by
    intro z hz
    have hzD := ball_subset_closedBall hz
    have hz₁ : z ≠ (1 : ℂ) := by rintro rfl; simp at hz
    have heq := cauchyRiemann_comp_complex (huniq z hzD) inverseCayley_mapsTo
      (hasDerivAt_I_mul_one_add_div_one_sub hz₁).differentiableAt
      (hu.mdifferentiableOn (by simp) _ (inverseCayley_mapsTo hzD))
      (hcr _ (inverseCayley_mapsTo hzD))
    have hnh : Floer.closedDisc ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    change mfderiv 𝓘(ℝ, ℂ) I v z Complex.I =
      J (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))
    rw [← mfderivWithin_of_mem_nhds hnh, hD z hzD hz₁, hv z hz₁]
    exact heq
  let d : Floer.HolomorphicDisc I (range j) J := ⟨d₀, hhol⟩
  have heval (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      d.val ((z - Complex.I) / (z + Complex.I)) = u z := by
    have hm := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz
    change v ((z - Complex.I) / (z + Complex.I)) = u z
    rw [hv _ hm.2]
    exact congrArg u (I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_im_nonneg hz))
  refine ⟨d, heval, ?_, ?_⟩
  · let S := Floer.closedDisc \ ({1} : Set ℂ)
    have hS : MeasurableSet S := measurableSet_closedBall.diff (measurableSet_singleton 1)
    have hbij : BijOn inverseCayley S boundaryHalfPlane :=
      bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff
    change (∫ z in Floer.closedDisc, boundaryAreaDensity form v Floer.closedDisc z) = _
    calc
      _ = ∫ z in S, boundaryAreaDensity form v Floer.closedDisc z :=
        (setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton (1 : ℂ)))).symm
      _ = ∫ z in S, ‖deriv inverseCayley z‖ ^ 2 •
          boundaryAreaDensity form u boundaryHalfPlane (inverseCayley z) := by
        refine setIntegral_congr_fun hS fun z hz ↦ ?_
        rw [boundaryAreaDensity, hD z hz.1 hz.2, hv z hz.2]
        exact boundaryAreaDensity_comp_complex form (huniq z hz.1) inverseCayley_mapsTo
          (hasDerivAt_I_mul_one_add_div_one_sub hz.2).differentiableAt
          (hu.mdifferentiableOn (by simp) _ (inverseCayley_mapsTo hz.1))
      _ = ∫ z in inverseCayley '' S, boundaryAreaDensity form u boundaryHalfPlane z :=
        (integral_image_eq_integral_norm_deriv_sq_smul
          (fun z (hz : z ∈ S) ↦
            (hasDerivAt_I_mul_one_add_div_one_sub hz.2).differentiableAt)
          hS hbij.injOn _).symm
      _ = _ := by rw [hbij.image_eq]
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨⟨_, (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hx).1⟩,
      ⟨_, (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hy).1⟩, ?_⟩
    simpa only [heval x hx, heval y hy] using hxy

end JainFirst.StableExtraction
