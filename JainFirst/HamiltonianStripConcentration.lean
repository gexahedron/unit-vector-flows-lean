module

public import JainFirst.HomogeneousStripConcentration
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripCompactnessRescaling

/-!
# Bounded-energy concentration for the original native Hamiltonian strips

The actual Hamiltonian time maps permit use of the homogeneous local bubble
analysis. All concentration masses equal the original Floer masses. The
forward time map returns the continuous limiting map to the original labels.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Every bounded-energy sequence for one fixed native Hamiltonian pair has a
single finite concentration set and an actual locally uniform limit away
from it. Both original boundary labels and the exact native density are
retained. The derivative bounds are given in the actual straightened gauge. -/
theorem exists_hamiltonianStrip_concentration_subseq
    (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) :
    ∃ δ > 0, ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v vStraight : ℂ → M),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ L₀) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ L₁) ∧
        ContinuousOn vStraight (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).complexMap)
          vStraight atTop (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, v z = chordFlow P 0 z.im (vStraight z)) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K, ‖fderivWithin ℝ
            (e ∘ (chordFlowStraightenedStrip hω (u (σ n))).complexMap) complexStrip z‖ ≤ C := by
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hL₁' : chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range P hω j₁]
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq
    (D := chordFlowStraightenedData P hω) hω he he' hj₀ hj₁' hL₀ hL₁' (fun _ _ ↦ rfl)
  refine ⟨δ, hδ, ?_⟩
  intro input output u A hA
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  obtain ⟨σ, Z, v, hσ, hZS, hcard, hmass, hv, hlim, _, _, hgrad⟩ :=
    hsub w (fun n ↦ (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n))
  let F (p : ℝ × M) : M := chordFlow P 0 p.1 p.2
  have hF : Continuous F := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  let S := complexStrip \ (Z : Set ℂ)
  let C := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  let V (z : ℂ) := F (z.im, v z)
  have him : TendstoLocallyUniformlyOn (fun (_ : ℕ) z ↦ z.im) Complex.im atTop S := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    intro ε hε _ _
    exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩
  have hV : ContinuousOn V S := hF.continuousOn.comp
    (continuous_im.continuousOn.prodMk hv) (mapsTo_univ _ _)
  have hlimV : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) V atTop S := by
    apply ((hC.uniformContinuousOn_of_continuous hF.continuousOn).comp_tendstoLocallyUniformlyOn
      (him.prodMk hlim) (show MapsTo (fun z ↦ (z.im, v z)) S C from
        fun z hz ↦ ⟨hz.1, mem_univ _⟩)
      (Eventually.of_forall fun n z hz ↦ ⟨hz.1, mem_univ _⟩)).congr
    intro n z hz
    exact chordFlowStraightenedStrip_complexMap_recover hω (u (σ n)) hz.1
  have hclosed₀ : IsClosed L₀ := hL₀ ▸ (isCompact_range hj₀.isEmbedding.continuous).isClosed
  have hclosed₁ : IsClosed L₁ := hL₁ ▸ (isCompact_range hj₁.isEmbedding.continuous).isClosed
  refine ⟨σ, Z, V, v, hσ, hZS, hcard, ?_, hV, hlimV, ?_, ?_, hv, hlim, ?_, hgrad⟩
  · intro z hz r hr
    simpa only [w, chordFlowStraightenedStrip_complexDensity] using hmass z hz r hr
  · intro z hz h₀
    apply hclosed₀.mem_of_tendsto (hlimV.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h₀]
    rw [h]
    exact (u (σ n)).complexMap_lower z.re
  · intro z hz h₁
    apply hclosed₁.mem_of_tendsto (hlimV.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) + Complex.I := by apply Complex.ext <;> simp [h₁]
    rw [h]
    exact (u (σ n)).complexMap_upper z.re
  · intro z _
    rfl

end JainFirst.Floer.V4
