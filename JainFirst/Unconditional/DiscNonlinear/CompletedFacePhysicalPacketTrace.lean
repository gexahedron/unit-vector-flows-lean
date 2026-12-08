module

public import JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeRestoredStageGeometry
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace

/-! Literal curved boundary values throughout the region of a completed
ordinary-stage coefficient section, over its original spatial tube. -/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 55000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {s : Finset E}
  {m : MixedStageCompatibleCoreMap G s}
  {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
  {T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m axes)}
  (C : CoefficientSection G φ axes m T A δ)

local notation "W" => StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4

/-- Nonlinear boundary values of every regional completed state, including
states outside the smooth core. -/
theorem coefficientSection_native_regional_trace (hδ : 0 ≤ δ)
    {b : W} (hb : b ∈ C.tube.region) (side : Bool) (u : ℝ) :
    stripMap (C.tube.map b) (u, if side then 1 else 0) ∈
      (mixedStageBoundaryBrane G φ s side).support := by
  refine C.tube.stripMap_mem_originalTrace_of_region hδ hb
    (fun d ↦ (mixedStageBoundaryBrane G φ s d).support) ?_ side u
  intro d v y _ hy
  change C.tube.tube ((v, if d then 1 else 0), y) ∈
    range (SelectedStageZero.boundaryEmbedding G φ s d)
  exact NativeRestoredStage.trace G φ axes m T C.tube C.compactTube_eq d v y hy

/-- info: 'JainFirst.Unconditional.DiscNonlinear.coefficientSection_native_regional_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientSection_native_regional_trace

end JainFirst.Unconditional.DiscNonlinear
