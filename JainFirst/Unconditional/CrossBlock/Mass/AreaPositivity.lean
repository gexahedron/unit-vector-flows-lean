module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessEnergy
public import JainFirst.StripBubbleEnergy
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import Mathlib.Analysis.Complex.Convex
import TauCeti.Topology.FiberBundle.Separation

/-!
# Positive area of nonconstant holomorphic discs and spheres on an arbitrary target

The existing energy-gap theorems (`exists_pos_disc_area_gap`, `exists_pos_sphere_area_gap`) assume a compact target.
The fixed cylinder is not compact. Here positivity of the area of one nonconstant disc or sphere, holomorphic for a
tame structure, is proved directly on an arbitrary target: the area density is continuous and nonnegative, and it
is positive wherever the derivative is nonzero; a map whose derivative vanishes on the open disc (or on the plane)
is constant.
-/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M} {form : SmoothTwoForm I M}

/-- The area density of a `C¹` map on a set with unique derivatives is continuous there. -/
theorem continuousOn_boundaryAreaDensity_of_contMDiffOn {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    {u : ℂ → M} (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S) (form : SmoothTwoForm I M) :
    ContinuousOn (boundaryAreaDensity form u S) S := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u S
  have htan (c : ℂ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (u z) (D z c)) S := by
    let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
    have h : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact (hu.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).comp
      h.continuousOn (fun _ hz ↦ hz)
  have hv (c : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (D z c)) S :=
    contMDiffOn_zero_iff.2 (htan c)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] i)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (hu.of_le (by simp)))
    (fun i ↦ by fin_cases i <;> exact hv _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun i ↦ by fin_cases i <;> rfl)

/-- A real-linear map on `ℂ` vanishing at `1` and at `i` vanishes. -/
theorem complexSource_clm_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (T : ℂ →L[ℝ] F) (h₁ : T 1 = 0) (hI : T Complex.I = 0) : T = 0 := by
  ext w
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, map_add, map_smul, map_smul, h₁, hI, smul_zero, smul_zero, add_zero]
  exact (zero_apply _).symm

private theorem uniqueDiffOn_closedDisc' : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, mem_ball_self one_pos⟩

/-- **A nonconstant disc, holomorphic for a tame structure, has positive area**, on an arbitrary target. -/
theorem holomorphicDisc_area_pos (u : HolomorphicDisc I L J) (hJ : form.Tames J)
    (hnc : u.val.Nonconstant) : 0 < u.val.area form := by
  obtain ⟨z₀, hz₀, hne⟩ : ∃ z ∈ openDisc, mfderiv 𝓘(ℝ, ℂ) I u.val z (1 : ℂ) ≠ 0 := by
    by_contra! hzero
    have hderiv : ∀ z ∈ openDisc, mfderiv 𝓘(ℝ, ℂ) I u.val z = 0 := by
      intro z hz
      refine complexSource_clm_eq_zero _ (hzero z hz) ?_
      exact (u.property z hz).trans ((congrArg _ (hzero z hz)).trans (map_zero _))
    have hdiff : MDifferentiableOn 𝓘(ℝ, ℂ) I u.val openDisc :=
      (u.val.smooth.mdifferentiableOn (by simp)).mono ball_subset_closedBall
    have hconst : EqOn u.val (fun _ ↦ u.val 0) openDisc := fun z hz ↦
      hdiff.apply_eq_of_mfderiv_eq_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        hderiv hz (mem_ball_self one_pos)
    have hEq : EqOn u.val (fun _ ↦ u.val 0) closedDisc :=
      hconst.of_subset_closure u.val.smooth.continuousOn continuousOn_const ball_subset_closedBall
        (closure_ball _ one_ne_zero).ge
    obtain ⟨z, w, hzw⟩ := hnc
    exact hzw ((hEq z.2).trans (hEq w.2).symm)
  have hd : mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc z₀ = mfderiv 𝓘(ℝ, ℂ) I u.val z₀ :=
    mfderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  have hpos : 0 < boundaryAreaDensity form u.val closedDisc z₀ := by
    rw [boundaryAreaDensity, u.cr_on_closedDisc z₀ (ball_subset_closedBall hz₀)]
    have hne' : mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc z₀ (1 : ℂ) ≠ 0 := by rwa [hd]
    exact (SmoothTwoForm.tames_iff.mp hJ) _ _ hne'
  have hcont := continuousOn_boundaryAreaDensity_of_contMDiffOn uniqueDiffOn_closedDisc'
    (u.val.smooth.of_le (by simp)) form
  have hint : IntegrableOn (boundaryAreaDensity form u.val closedDisc) closedDisc :=
    hcont.integrableOn_compact (isCompact_closedBall 0 1)
  rw [Disc.area, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz ↦ u.areaDensity_nonneg hJ hz) hint]
  let U := openDisc ∩ boundaryAreaDensity form u.val closedDisc ⁻¹' Ioi 0
  have hUo : IsOpen U := (hcont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hsub : U ⊆ support (boundaryAreaDensity form u.val closedDisc) ∩ closedDisc :=
    fun z hz ↦ ⟨(mem_Ioi.1 hz.2).ne', ball_subset_closedBall hz.1⟩
  exact (hUo.measure_pos volume ⟨z₀, hz₀, hpos⟩).trans_le (measure_mono hsub)

/-- **A nonconstant sphere, holomorphic for a tame structure, has positive area**, on an arbitrary target. -/
theorem holomorphicSphere_area_pos [I.Boundaryless] (s : HolomorphicSphere J) (hJ : form.Tames J)
    (hnc : ∃ x y, s.val x ≠ s.val y) : 0 < s.area form := by
  let v : ℂ → M := fun z ↦ s.val (z : OnePoint ℂ)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v := s.property.1.comp hc
  obtain ⟨z₀, hne⟩ : ∃ z : ℂ, mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ) ≠ 0 := by
    by_contra! hzero
    have hderiv : ∀ z ∈ (univ : Set ℂ), mfderiv 𝓘(ℝ, ℂ) I v z = 0 := by
      intro z _
      refine complexSource_clm_eq_zero _ (hzero z) ?_
      exact (s.property.2 z).trans ((congrArg _ (hzero z)).trans (map_zero _))
    have hconst : EqOn s.val (fun _ ↦ s.val ((0 : ℂ) : OnePoint ℂ)) (range ((↑) : ℂ → OnePoint ℂ)) := by
      rintro _ ⟨z, rfl⟩
      exact (hv.mdifferentiable (by simp)).mdifferentiableOn.apply_eq_of_mfderiv_eq_zero isOpen_univ
        isPreconnected_univ hderiv (mem_univ z) (mem_univ 0)
    have hEq := Continuous.ext_on OnePoint.denseRange_coe s.property.1.continuous continuous_const hconst
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((congrFun hEq x).trans (congrFun hEq y).symm)
  have key (z : ℂ) : boundaryAreaDensity form v univ z =
      form.eval₂ (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))
        (J (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))) := by
    rw [boundaryAreaDensity, mfderivWithin_univ]
    exact congrArg (form.eval₂ (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))) (s.property.2 z)
  have hpos : 0 < boundaryAreaDensity form v univ z₀ := by
    rw [key]
    exact (SmoothTwoForm.tames_iff.mp hJ) _ _ hne
  have hnonneg (z : ℂ) : 0 ≤ boundaryAreaDensity form v univ z := by
    rw [key]
    by_cases h : mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ) = 0
    · rw [h]
      simp
    · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ h).le
  have hcont : Continuous (boundaryAreaDensity form v univ) :=
    continuousOn_univ.1 (continuousOn_boundaryAreaDensity_of_contMDiffOn uniqueDiffOn_univ
      (hv.of_le (by simp)).contMDiffOn form)
  have hint := integrable_sphere_areaDensity (form := form) s
  change 0 < ∫ z : ℂ, boundaryAreaDensity form v univ z
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg) hint]
  have hUo : IsOpen (support (boundaryAreaDensity form v univ)) := hcont.isOpen_support
  exact hUo.measure_pos volume ⟨z₀, hpos.ne'⟩

end JainFirst.Unconditional.CrossBlock
