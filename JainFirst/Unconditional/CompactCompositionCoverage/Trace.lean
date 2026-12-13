module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed

/-! A common trace radius over the varying relative equations.
The fibre calculation of the fixed-brane trace lemma uses only the
common coefficients and the two compact supports. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactCompositionCoverage

open ContinuationBreakingTraces

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]


theorem composition_traces
    {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb} (A : FixedCoefficients incl F)
    {lower upper : Set M} (hl : IsCompact lower) (hu : IsCompact upper)
    (low high : BraneData I M) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hlowE : IsSmoothEmbedding low.model I ∞ low.embedding)
    (hhighE : IsSmoothEmbedding high.model I ∞ high.embedding)
    (h₀ : low.support = lower) (h₁ : high.support = upper) :
    ∃ r > (0 : ℝ), r ≤ A.radius ∧
      ∀ {K : ContinuationData form} {δ : ℝ}
        {i o : C(ChordInterval,M)} {p : C(Square,M)}
        (W : FramedSectionAt K δ (fun _ ↦ lower) (fun _ ↦ upper)
          (fun _ ↦ low) (fun _ ↦ high) i o A p),
        (∀ s, ∀ v ∈ ball (0 : X) r,
          W.tube.tube ((s,0),v) ∈ lower ↔ v ∈ W.planes false s) ∧
        (∀ s, ∀ v ∈ ball (0 : X) r,
          W.tube.tube ((s,1),v) ∈ upper ↔ v ∈ W.planes true s) := by
  have _ : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨r₀, hr₀, hr₀le, H₀⟩ := exists_uniform_traceRadius incl incl.isSmoothEmbedding.isEmbedding
    low hlowE A.readout A.readout_smooth A.featureSet_compact A.readout_injective hl h₀.ge
    A.radius_pos
  obtain ⟨r₁, hr₁, hr₁le, H₁⟩ := exists_uniform_traceRadius incl incl.isSmoothEmbedding.isEmbedding
    high hhighE A.readout A.readout_smooth A.featureSet_compact A.readout_injective hu h₁.ge
    A.radius_pos
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,(min_le_left _ _).trans hr₀le,?_⟩
  intro K δ i o p W
  constructor <;> intro s v hv
  · have hz : ((s, 0) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have hsup := Set.ext_iff.mp h₀.symm
    rw [hsup]
    have hvA : v ∈ ball (0 : X) A.radius :=
      ball_subset_ball ((min_le_left _ _).trans hr₀le) hv
    constructor
    · intro hmem
      refine H₀ (fun v ↦ W.tube.tube ((s, 0), v)) (stripMap W.features (s, 0)) (W.planes false s)
        (W.features_mem _) ((fibre_contMDiffOn W) hz) ((fibre_injOn W) _)
        (fun q hq ↦ (fibre_mfderiv_injective W) _ hq) (fun q hq ↦ (fibre_readout W) hz hq) ?_
        ((finrank_planes_false W) low hlowE.isEmbedding.injective
          (fun y ↦ hlowE.isImmersion.mfderiv_injective (by simp) y) s rfl) ?_ v
        (ball_subset_ball (min_le_left _ _) hv) hmem
      · exact W.lower_fibre s 0 (Submodule.zero_mem _) (mem_ball_self A.radius_pos)
      · intro q hq
        rw [← hsup]
        exact W.lower_fibre s q hq.1 hq.2
    · intro hvQ
      rw [← hsup]
      exact W.lower_fibre s v hvQ hvA
  · have hz : ((s, 1) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have hsup := Set.ext_iff.mp h₁.symm
    rw [hsup]
    have hvA : v ∈ ball (0 : X) A.radius :=
      ball_subset_ball ((min_le_right _ _).trans hr₁le) hv
    constructor
    · intro hmem
      refine H₁ (fun v ↦ W.tube.tube ((s, 1), v)) (stripMap W.features (s, 1)) (W.planes true s)
        (W.features_mem _) ((fibre_contMDiffOn W) hz) ((fibre_injOn W) _)
        (fun q hq ↦ (fibre_mfderiv_injective W) _ hq) (fun q hq ↦ (fibre_readout W) hz hq) ?_
        ((finrank_planes_true W) high hhighE.isEmbedding.injective
          (fun y ↦ hhighE.isImmersion.mfderiv_injective (by simp) y) s rfl) ?_ v
        (ball_subset_ball (min_le_right _ _) hv)
        hmem
      · exact W.upper_fibre s 0 (Submodule.zero_mem _) (mem_ball_self A.radius_pos)
      · intro q hq
        rw [← hsup]
        exact W.upper_fibre s q hq.1 hq.2
    · intro hvQ
      rw [← hsup]
      exact W.upper_fibre s v hvQ hvA

end JainFirst.Unconditional.CompactCompositionCoverage
