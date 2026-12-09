module

public import JainFirst.NativeStripDensityBound
public import JainFirst.HomogeneousStripLimitMass
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact compact-window mass convergence on the punctured strip

On compact sets away from the finite concentration set, the actual gradient
bound dominates the densities. Canonical first jets identify their interior
limit. Zero extensions give the same convergence on closed windows.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The local masses on each compact window away from concentration tend to
the actual area of the smooth part of the limit on that window. -/
theorem tendsto_nativeCompactMass_of_homogeneous_jets
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I p).source))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ complexStrip \ ↑Z)
    (hgrad : ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ B) :
    Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop
      (𝓝 (∫ z in K ∩ ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z),
        boundaryAreaDensity form v univ z)) := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  let f := boundaryAreaDensity form v univ
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hpt := (homogeneousStrip_limit_local_mass u hH hΩ (fun _ hz ↦ hz.1) hv hval hjets).1
  have ht : ∀ z ∈ K, Tendsto (fun n ↦ (u n).complexDensity z) atTop (𝓝 (Ω.indicator f z)) := by
    intro z hz
    by_cases h : z.im ∈ Ioo (0 : ℝ) 1
    · have hzΩ : z ∈ Ω := ⟨h, (hKS hz).2⟩
      rw [indicator_of_mem hzΩ]
      exact hpt z hzΩ
    · have hzΩ : z ∉ Ω := fun hh ↦ h hh.1
      have hpre : z ∉ Complex.equivRealProdCLM ⁻¹' openStrip := h
      rw [indicator_of_notMem hzΩ]
      simpa only [Strip.complexDensity, indicator_of_notMem hpre] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨C, hC, hdom⟩ := exists_nativeComplexDensity_le_gradient_sq he he' hH
    (input := input) (output := output)
  obtain ⟨B, hB⟩ := hgrad
  let bound := C * (max B 0) ^ 2
  have hbound (n : ℕ) : ∀ᵐ z ∂volume.restrict K, ‖(u n).complexDensity z‖ ≤ bound :=
    ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ by
      rw [Real.norm_of_nonneg ((u n).complexDensity_nonneg z)]
      apply (hdom (u n) z).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact pow_le_pow_left₀ (norm_nonneg _) ((hB n z hz).trans (le_max_left _ _)) 2
  have hg := tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ ↦ bound)
    (Eventually.of_forall fun n ↦ (u n).integrable_complexDensity.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self)
    (Eventually.of_forall hbound) (integrableOn_const hK.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK.measurableSet ht)
  rw [integral_indicator hΩ.measurableSet, Measure.restrict_restrict hΩ.measurableSet,
    inter_comm Ω K] at hg
  exact hg

end JainFirst.Floer
