module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles
public import JainFirst.Floer.NativeStripFiniteSelectedConservation
public import JainFirst.Floer.NativeStripEmptySelected
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Pairwise.NativeGraphStrips

/-!
# Conservation on the original nonconcentrating ordinary selection

For every finite selected family, including the empty family, the full
original energy converges to the sum of the actual filled-profile energies
and the original integral relative class is eventually their sum. The
same ordinary stage supplies the geometric neck and excision inputs.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageLowDimConservation

open Floer Floer.V4 GraphCoefficients NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- All original energy and the full signed integral class are conserved
on the supplied ordinary selection when its concentration sets are empty.
No additional subsequence or neck, body, class or energy premise is used. -/
theorem ordinaryStage_selected_noBubble_conservation
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output} {A : ℝ}
    (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  let B₀ := graphBranes G φ Floer.V2.Label.vertex
  let B₁ := nativeStageBrane stage
  let : B₀.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B₀.carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold B₀.model ∞ B₀.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : B₁.model.Boundaryless := by
    change (nativeStageModel stage).Boundaryless
    infer_instance
  let : CompactSpace B₁.carrier := by
    change CompactSpace (NativeStageCarrier stage)
    infer_instance
  let : IsManifold B₁.model ∞ B₁.carrier := (nativeStageBrane_valid stage).1
  cases N with
  | zero =>
    have hSmall : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
        (u (σ n)).longitudinalWindowMass r 2 < η := by
      intro η hη
      obtain ⟨R, _, hR⟩ := hLevels.2.2.2 η hη
      exact hR.mono fun _ hn r ↦ hn r (fun i ↦ i.elim0)
    obtain ⟨_, hEnergy, hStationary⟩ := ordinaryStage_small_windows_eventually_stationary
      G φ P (u ∘ σ) (fun n ↦ hA (σ n)) hSmall
    refine ⟨by simpa only [Fin.sum_univ_zero, Function.comp_apply] using hEnergy, ?_⟩
    exact hStationary.mono fun n hn ↦
      (stationaryStrip_polygonClass_zero (u (σ n)) hn).trans (Fin.sum_univ_zero _).symm
  | succ N =>
    obtain ⟨retracts⟩ := exists_stageSquareNeighborhoodRetracts G φ stage
    exact nativeStrip_selected_finite_class_energy
      (I₀ := B₀.model) (I₁ := B₁.model) (j₀ := B₀.embedding) (j₁ := B₁.embedding)
      (P := P.data stage)
      (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
      (sphereProductForm_isSymplectic (Dart E))
      (stageNondegenerate G φ axes F aL P stage)
      (range_vertexBraneParam G φ).symm (range_nativeStageParam stage).symm
      (ordinaryStage_chordInitial_discrete G φ P stage) retracts
      (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2 hZ

end JainFirst.Pairwise.NativeSelectedStageLowDimConservation
