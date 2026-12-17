module

public import JainFirst.Floer.NativeStripC0GradientBlowup
public import JainFirst.Floer.NativeStripC0GradientCompact
import all JainFirst.StripBubble3NativePlane

/-!
# Compact gradient bounds from native C0 convergence

For one fixed homogeneous strip equation and compact smooth Lagrangian
boundary supports, locally uniform convergence on the closed strip gives
uniform embedded first-derivative bounds on each compact source set. Both
boundary edges and the complete original sequence are retained. The result
requires neither an energy budget nor a concentration-free extraction.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- The actual original homogeneous strips have uniformly bounded embedded
first derivatives on every compact subset of the closed strip. No higher
regularity or energy convergence is a hypothesis. -/
theorem nativeStrip_compact_gradient_bound_of_locallyUniformly
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (v : ℂ → M) (hv : ContinuousOn v complexStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop complexStrip) :
    ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C := by
  intro K hK hKS
  apply nativeC0_compact_uniform_bound_of_no_diverging_diagonal
    (fun n z ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖) K hK
  · intro n
    have hf : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
    exact ((hf.continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm).mono hKS
  · intro φ z z₀ hφ hz hlim hblow
    exact nativeStrip_no_gradient_blowup_of_locallyUniformly hω he he' hj₀ hj₁ hL₀ hL₁
      (fun n ↦ u (φ n)) hH hv (hval.comp_tendsto hφ)
      (fun n ↦ hKS (hz n)) hlim hblow

end JainFirst.Floer.V4
