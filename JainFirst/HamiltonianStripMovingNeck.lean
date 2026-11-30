module

public import JainFirst.NativeStripMovingNeck
public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.StripCompactnessRescaling

/-! # Whole-neck estimates for the original Hamiltonian pair -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord P L₀ L₁}

/-- The original native mass gives uniform slice widths and full embedded
within-derivative bounds in the actual Hamiltonian moving frame. Both
labelled edges and the literal chosen pair are retained. -/
theorem hamiltonianStrip_movingNeck_controls
    {e : M → V} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, V) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {W : ℕ → Set ℂ} {core : ℕ → Set ℝ}
    (hW : ∀ n s, s ∈ core n → affineFootprint (s : ℂ) 1
      (complexStrip ∩ closedBall 0 2) ⊆ W n)
    (hMass : Tendsto (fun n ↦ ∫ z in W n, (u n).complexDensity z) atTop (𝓝 0)) :
    let v (n : ℕ) := chordFlowStraightenedStrip hω (u n)
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ core n, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((v n).complexMap ((s : ℂ) + t • Complex.I)) ((v n).complexMap (s : ℂ)) < ε) ∧
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ complexStrip, z.re ∈ core n →
      ‖fderivWithin ℝ (e ∘ (v n).complexMap) complexStrip z‖ ≤ B := by
  let v (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hL₁' : chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range P hω j₁]
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hA' (n : ℕ) : (v n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hMass' : Tendsto (fun n ↦ ∫ z in W n, (v n).complexDensity z) atTop (𝓝 0) := by
    simpa only [v, chordFlowStraightenedStrip_complexDensity] using hMass
  exact ⟨nativeStrip_movingNeck_sliceWidth he he' hω hj₀ hj₁' hL₀ hL₁' v
      (fun _ _ ↦ rfl) hA' hW hMass',
    nativeStrip_movingNeck_gradientBound he he' hω hj₀ hj₁' hL₀ hL₁' v
      (fun _ _ ↦ rfl) hA' hW hMass'⟩

end JainFirst.Floer.V4
