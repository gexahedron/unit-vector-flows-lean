module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration

/-!
# Chart-free mean value control on the original ordinary stage

Both physical branes are the actual vertex and selected stage branes. The
independent-boundary estimate works for their two frozen structures without
requiring agreement between them or any target-chart containment premise.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

include φ in
/-- One genuine graph-stage datum has a uniform physical mean value estimate
on both closed strip edges, on the full original generator and strip carriers. -/
theorem ordinaryStage_smallEnergy_complex_derivative
    (D : StripData (sphereProductForm (Dart E))) (stage : Finset E) :
    ∃ δ > 0, ∃ C ≥ 0,
      ∀ (input output : mixedStageChord G D stage)
        (u : Strip D input output) ⦃z : ℂ⦄ ⦃r : ℝ⦄,
        z ∈ complexStrip → 0 < r → r ≤ 1 / 4 →
        r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w < δ →
        r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ u.complexMap)
          complexStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w) := by
  let B := graphBranes G φ Floer.V2.Label.vertex
  let S := nativeStageBrane stage
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B.carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : S.model.Boundaryless := by change (nativeStageModel stage).Boundaryless; infer_instance
  let : CompactSpace S.carrier := by change CompactSpace (NativeStageCarrier stage); infer_instance
  let : IsManifold S.model ∞ S.carrier := (nativeStageBrane_valid stage).1
  have h := PhysicalCoordinates.exists_strip_smallEnergy_complex_independent_boundaries
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    ((sphereProductInclusion_isImmersion (Dart E)).contMDiff.of_le (by simp))
    (sphereProductInclusion_isometry (Dart E)).isEmbedding
    (graphBranes_valid G φ Floer.V2.Label.vertex).2.1 (nativeStageBrane_valid stage).2.1 D
  have hL₀ : range B.embedding = G.vertexConstraint := range_vertexBraneParam G φ
  have hL₁ : range S.embedding = edgeStage stage := range_nativeStageParam stage
  change ∃ δ > 0, ∃ C ≥ 0, ∀ (input output : HamiltonianChord D
    G.vertexConstraint (edgeStage stage)) (u : Strip D input output) ⦃z : ℂ⦄ ⦃r : ℝ⦄,
    z ∈ complexStrip → 0 < r → r ≤ 1 / 4 →
    r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w < δ →
    r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ u.complexMap)
      complexStrip z‖ ^ 2 ≤
      C * (r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w)
  rw [← hL₀, ← hL₁]
  exact h

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
