module

public import JainFirst.Unconditional.FixedContinuationEnergy.LabelArea

/-! Integrate all the original labelled sides with their own atlases.
On a single disc the evaluation agrees with that brane's own area. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Extraction.EnergyArea

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SecondCountableTopology M] [SigmaCompactSpace M]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}

theorem exists_labelled_area
    (B : O → BraneData I M) {L : O → Set M}
    (hL : ∀ i, (B i).support = L i) (hB : ∀ i, (B i).Valid hω)
    (hc : mextDeriv form.val = 0) :
    ∃ A : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ, ReadsArea L form A ∧
      ∀ i (z : DiscClass (M := M) (L i)), A (PolygonClass.disc (X := TopCat.of M) L i z) =
        labelArea (B i) (hL i) (hB i) hc z := by
  let (i : O) : ChartedSpace (B i).chartSpace (L i) :=
    supportCharts (B i) (hL i) (hB i).2.1.isSmoothEmbedding.isEmbedding
  let (i : O) : IsManifold (B i).model ∞ (L i) := label_manifold (B i) (hL i) (hB i)
  let (i : O) : SigmaCompactSpace (L i) := label_compact (B i) (hL i) (hB i)
  have he (i) := label_embedding (B i) (hL i) (hB i)
  have hz (i) := label_zero (B i) (hL i) (hB i)
  refine ⟨_,readsArea L (fun i ↦ (B i).model) form hc he hz,fun i z ↦ ?_⟩
  exact areaEvaluationFamily_disc L (fun i ↦ (B i).model) form hc
    (fun j ↦ (he j).contMDiff) hz i z

end JainFirst.Unconditional.FixedContinuationEnergy
