module

public import JainFirst.Floer.DiscAnalysis
import Mathlib.Analysis.Complex.Convex
import TauCeti.Topology.FiberBundle.Separation

/-!
# Area densities of holomorphic discs

The interior holomorphic equation extends to the within derivative on the closed disc.
Tameness makes the resulting area density nonnegative, including on the boundary.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J₀ : SmoothAlmostComplexStructure I M} {form : SmoothTwoForm I M}

private theorem uniqueDiffOn_closedDisc : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, mem_ball_self one_pos⟩

private theorem continuousOn_discTangent (u : Disc I L) (v : ℂ) :
    ContinuousOn (fun z ↦ TotalSpace.mk' E (u z)
      (mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z v)) closedDisc := by
  let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, v)
  have h : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hu := u.smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)
  exact (hu.continuousOn_tangentMapWithin le_rfl uniqueDiffOn_closedDisc.uniqueMDiffOn).comp
    h.continuousOn (fun _ hz ↦ hz)

/-- A smooth disc has integrable area density on the closed disc. -/
theorem Disc.integrableOn_areaDensity (u : Disc I L) :
    IntegrableOn (boundaryAreaDensity form u closedDisc) closedDisc := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc
  have hv (c : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (D z c)) closedDisc :=
    contMDiffOn_zero_iff.2 (continuousOn_discTangent u c)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] i)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (u.smooth.of_le (by simp))) (fun i ↦ by fin_cases i <;> exact hv _)
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun i ↦ by fin_cases i <;> rfl)

/-- At the boundary the within derivative of a smooth holomorphic disc still satisfies
the Cauchy–Riemann equation. -/
theorem HolomorphicDisc.cr_on_closedDisc (u : HolomorphicDisc I L J₀) :
    ∀ z ∈ closedDisc, mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc z Complex.I =
      J₀ (u.val z) (mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc z (1 : ℂ)) := by
  let d := mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc
  let f (z : ℂ) := TotalSpace.mk' E (u.val z) (d z Complex.I)
  let g (z : ℂ) := TotalSpace.mk' E (u.val z) (J₀ (u.val z) (d z (1 : ℂ)))
  have hf : ContinuousOn f closedDisc := continuousOn_discTangent u.val Complex.I
  have hJ := (J₀.toEndomorphism.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
    (u.val.smooth.of_le (by simp))
  have hg : ContinuousOn g closedDisc :=
    (hJ.clm_bundle_apply (contMDiffOn_zero_iff.2 (continuousOn_discTangent u.val 1))).continuousOn
  have h : EqOn f g openDisc := by
    intro z hz
    have hd : d z = mfderiv 𝓘(ℝ, ℂ) I u.val z := mfderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    change TotalSpace.mk' E (u.val z) (d z Complex.I) =
      TotalSpace.mk' E (u.val z) (J₀ (u.val z) (d z (1 : ℂ)))
    rw [hd, u.property z hz]
  have heq := h.of_subset_closure hf hg ball_subset_closedBall (closure_ball _ one_ne_zero).ge
  exact fun z hz ↦ congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) (heq hz)

/-- A tame holomorphic disc has nonnegative area, pointwise on the closed disc. -/
theorem HolomorphicDisc.areaDensity_nonneg (u : HolomorphicDisc I L J₀)
    (hJ : form.Tames J₀) {z : ℂ} (hz : z ∈ closedDisc) :
    0 ≤ boundaryAreaDensity form u.val closedDisc z := by
  rw [boundaryAreaDensity, u.cr_on_closedDisc z hz]
  by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I u.val closedDisc z (1 : ℂ) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ h).le

/-- The area of a disc holomorphic for a tame structure is nonnegative. -/
theorem HolomorphicDisc.area_nonneg (u : HolomorphicDisc I L J₀) (hJ : form.Tames J₀) :
    0 ≤ u.val.area form :=
  setIntegral_nonneg measurableSet_closedBall (fun _ hz ↦ u.areaDensity_nonneg hJ hz)

end JainFirst.Floer
