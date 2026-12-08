module

public import JainFirst.Pairwise.NativeRestoredStageGeometry
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry

/-! Full regional nonlinear boundary support on the literally supplied
native tube, before building any completed equation or choosing a radius. -/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {s : Finset E} {m : MixedStageCompatibleCoreMap G s}
  {δ : ℝ} {T : StripProductTransport (m.straightened axes)}

/-- Every completed regional state has the literal original labels,
not just the smooth core. This applies at the exact chosen radius S.r. -/
theorem nativeDiscSuppliedRegionalTrace
    (R : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : R.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (hδ : 0 ≤ δ)
    (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4)
    (hb : b ∈ R.region) (side : Bool) (u : ℝ) :
    stripMap (R.map b) (u, if side then 1 else 0) ∈
      (mixedStageBoundaryBrane G φ s side).support := by
  refine R.stripMap_mem_originalTrace_of_region hδ hb
    (fun d ↦ (mixedStageBoundaryBrane G φ s d).support) ?_ side u
  intro d v y _ hy
  change R.tube ((v, if d then 1 else 0), y) ∈
    range (SelectedStageZero.boundaryEmbedding G φ s d)
  exact NativeRestoredStage.trace G φ axes m T R hTube d v y hy

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscSuppliedRegionalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscSuppliedRegionalTrace

end JainFirst.Unconditional.DiscNonlinear
