module

public import JainFirst.NativeStripGraphMap
public import JainFirst.CompactnessPunctureLimit
import all JainFirst.StableExtraction3Source
import all TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# Actual finite-area interior filling for the time-dependent strip limit

The graph takes values in a compact product. Its horizontal term has finite
area on the chosen bounded window. The compact-target removal theorem fills
that graph, whose first coordinate remains the same finite affine inclusion.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M} (D : StripData form)

/-- A finite-area puncture of the actual strip-time-dependent homogeneous
limit is smoothly removable on a smaller ball, with the literal limit map
and actual native structure. No globally frozen vertical structure is used. -/
theorem exists_nativeStripTime_interior_filling
    (hω : form.IsSymplectic) {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn Iℂ I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv Iℂ I u z Complex.I =
      D.complexStructure.freezeSmooth z.im (u z) (mfderiv Iℂ I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀})) :
    ∃ r ∈ Ioo 0 R, ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      let v := Function.update u z₀ q
      ContMDiffOn Iℂ I ∞ v (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, mfderiv Iℂ I v z Complex.I =
          D.complexStructure.freezeSmooth z.im (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_nativeStripTime_compactification z₀
  obtain ⟨r₀, hr₀, hτr⟩ := Metric.mem_nhds_iff.1 hτ
  let r := min R r₀ / 2
  have hr : 0 < r := half_pos (lt_min hR hr₀)
  have hrR : r < R := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_left _ _)
  have hrτ : r < r₀ := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_right _ _)
  have htime (z : ℂ) (hz : z ∈ ball z₀ r) : τ (z : S²) = z.im :=
    hτr (ball_subset_ball hrτ.le hz)
  let U := ball z₀ r \ {z₀}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUR : U ⊆ ball z₀ R \ {z₀} := fun _ hz ↦ ⟨ball_subset_ball hrR.le hz.1, hz.2⟩
  let g (z : ℂ) : S² × M := ((z : S²), u z)
  have hcoe : ContMDiff Iℂ Iℂ ∞ ((↑) : ℂ → S²) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hg : ContMDiffOn Iℂ ((Iℂ).prod I) 3 g U :=
    (hcoe.of_le (by simp)).contMDiffOn.prodMk (hu.mono hUR)
  have hder (z : ℂ) (hz : z ∈ U) : MDifferentiableAt Iℂ I u z :=
    ((hu.mono hUR).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by norm_num)
  let J := nativeStripTimeGraphStructure D τ
  have hCRg (z : ℂ) (hz : z ∈ U) : mfderiv Iℂ ((Iℂ).prod I) g z Complex.I =
      J (g z) (mfderiv Iℂ ((Iℂ).prod I) g z (1 : ℂ)) :=
    (nativeStripGraph_equation_iff D τ (htime z hz.1) (hder z hz)).2 (hCR z (hUR hz))
  have harea₁ : IntegrableOn (boundaryAreaDensity OnePoint.fubiniStudyForm
      ((↑) : ℂ → S²) univ) U :=
    (StableExtraction.continuousOn_boundaryAreaDensity OnePoint.fubiniStudyForm
      uniqueDiffOn_univ (hcoe.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn).mono
        (subset_univ (closedBall z₀ r)) |>.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
          (fun _ hz ↦ ball_subset_closedBall hz.1)
  have hareaG : IntegrableOn (boundaryAreaDensity (OnePoint.fubiniStudyForm.prod form) g univ) U := by
    apply (harea₁.add (harea.mono_set hUR)).congr
    exact ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦
      (nativeStripGraph_areaDensity (form := form) (hder z hz)).symm
  obtain ⟨q, hq, hsm, hqCR⟩ := exists_contMDiffOn_update_of_finite_area
    (OnePoint.isSymplectic_fubiniStudyForm.prod hω) (nativeStripTimeGraphStructure_tames D τ)
    hr hg hCRg hareaG
  have hq₁ : q.1 = (z₀ : S²) := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    ((OnePoint.continuous_coe.tendsto z₀).mono_left nhdsWithin_le_nhds)
  let v := Function.update u z₀ q.2
  have hupdate : Function.update g z₀ q = fun z : ℂ ↦ ((z : S²), v z) := by
    funext z
    by_cases hz : z = z₀
    · subst z
      exact by simp [v, ← hq₁]
    · simp [g, v, Function.update_of_ne hz]
  change ContMDiffOn Iℂ ((Iℂ).prod I) ∞ (Function.update g z₀ q) (ball z₀ r) at hsm
  rw [hupdate] at hsm
  have hv : ContMDiffOn Iℂ I ∞ v (ball z₀ r) := contMDiff_snd.comp_contMDiffOn hsm
  refine ⟨r, ⟨hr, hrR⟩, q.2, continuous_snd.continuousAt.tendsto.comp hq, hv, ?_⟩
  intro z hz
  have hq' := hqCR z hz
  change mfderiv Iℂ ((Iℂ).prod I) (Function.update g z₀ q) z Complex.I =
    J (Function.update g z₀ q z) (mfderiv Iℂ ((Iℂ).prod I) (Function.update g z₀ q) z (1 : ℂ)) at hq'
  rw [hupdate] at hq'
  exact (nativeStripGraph_equation_iff D τ (htime z hz)
    ((hv.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))).1 hq'

end JainFirst.Floer
