module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryConfiguredTarget
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Unconditional.StageCollarSobolev.OrdinaryConfiguredTarget

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

/-- Branes at the actual ordinary native labels, not another ordered pair. -/
def stageRetainedNativeBranes (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    Option (Finset E) → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  | none => graphBranes G φ JainFirst.Floer.V2.Label.vertex
  | some s => nativeStageBrane s

theorem stage_frozen_brane_order (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Finset E) :
    ordinaryOriginalPolygonBranes G φ s =
      stageRetainedNativeBranes G φ ∘ FloerGeometry.sideLabels (![none,some s] :
        Fin 2 → Option (Finset E)) := by
  funext i
  fin_cases i <;> rfl

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance
