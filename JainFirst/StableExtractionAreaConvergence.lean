module

public import JainFirst.StableExtractionArea
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact-subset area convergence in fixed coordinates

Locally uniform convergence of values and first derivatives implies locally uniform
convergence of the coordinate pullback density of a continuous two-form. On compact
source subsets this implies convergence of the area integrals by dominated convergence.
The argument applies without change to compact sets meeting the source boundary.

The manifold application still has to identify the coordinate density with
`boundaryAreaDensity` in the target charts used for the extracted limit.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.StableExtraction

/-- Continuous composition preserves local uniform convergence when the limit is
continuous. Continuity of the outer map is only needed at the limiting image points. -/
theorem tendstoLocallyUniformlyOn_comp_of_continuousAt
    {X V Y ι : Type*} [TopologicalSpace X] [UniformSpace V] [UniformSpace Y]
    {l : Filter ι} {S : Set X} {u : ι → X → V} {v : X → V} {f : V → Y}
    (hv : ContinuousOn v S) (hconv : TendstoLocallyUniformlyOn u v l S)
    (hf : ∀ x ∈ S, ContinuousAt f (v x)) :
    TendstoLocallyUniformlyOn (fun n ↦ f ∘ u n) (f ∘ v) l S := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hconv ⊢
  intro x hx
  have hv' : Tendsto (fun p : ι × X ↦ v p.2) (l ×ˢ 𝓝[S] x) (𝓝 (v x)) :=
    Filter.Tendsto.comp (hv x hx) tendsto_snd
  have hu' := hv'.congr_uniformity (hconv x hx)
  have hfv := (hf x hx).tendsto.comp hv'
  have hfu := (hf x hx).tendsto.comp hu'
  exact (hfv.prodMk_nhds hfu).mono_right (nhds_le_uniformity (f (v x)))

/-- Locally uniform convergence of continuous real densities gives convergence of their
integrals on any compact subset of the convergence domain. -/
theorem tendsto_setIntegral_of_locallyUniformlyOn {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    {S : Set ℂ} (he : ∀ n, ContinuousOn (e n) S) (hg : ContinuousOn g S)
    (hconv : TendstoLocallyUniformlyOn e g atTop S)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) :
    Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hwhole := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hconv.mono hKS)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hKS)
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n ↦ ((he n).mono hKS).aestronglyMeasurable hK.measurableSet)
    ⟨C + 1, ?_⟩ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwhole 1 one_pos] with n hn
    refine ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ ?_
    have h := hn z hz
    rw [dist_comm, dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (e n z) (g z), hC z hz]
  · exact ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ hconv.tendsto_at (hKS hz)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- First-order local uniform convergence gives compact-subset convergence of pullback
area integrals in a fixed target coordinate system with continuous two-form coefficients.
The linear maps can be within derivatives, so compact subsets may meet the source boundary. -/
theorem tendsto_setIntegral_coordinate_areaDensity
    {S : Set ℂ} {u : ℕ → ℂ → W} {v : ℂ → W}
    {D : ℕ → ℂ → ℂ →L[ℝ] W} {D₀ : ℂ → ℂ →L[ℝ] W}
    {ω : W → W →L[ℝ] W →L[ℝ] ℝ} (hω : Continuous ω)
    (hu : ∀ n, ContinuousOn (u n) S) (hv : ContinuousOn v S)
    (hD : ∀ n, ContinuousOn (D n) S) (hD₀ : ContinuousOn D₀ S)
    (hconv : TendstoLocallyUniformlyOn u v atTop S)
    (hDconv : TendstoLocallyUniformlyOn D D₀ atTop S)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) :
    Tendsto (fun n ↦ ∫ z in K, ω (u n z) (D n z 1) (D n z Complex.I)) atTop
      (𝓝 (∫ z in K, ω (v z) (D₀ z 1) (D₀ z Complex.I))) := by
  let F : W × (ℂ →L[ℝ] W) → ℝ := fun p ↦ ω p.1 (p.2 1) (p.2 Complex.I)
  have hF : Continuous F :=
    ((hω.comp continuous_fst).clm_apply (continuous_snd.clm_apply continuous_const)).clm_apply
      (continuous_snd.clm_apply continuous_const)
  have hlocal := tendstoLocallyUniformlyOn_comp_of_continuousAt (hv.prodMk hD₀)
    (hconv.prodMk hDconv) (fun _ _ ↦ hF.continuousAt)
  exact tendsto_setIntegral_of_locallyUniformlyOn
    (fun n ↦ hF.comp_continuousOn ((hu n).prodMk (hD n)))
    (hF.comp_continuousOn (hv.prodMk hD₀)) hlocal hK hKS

end JainFirst.StableExtraction
