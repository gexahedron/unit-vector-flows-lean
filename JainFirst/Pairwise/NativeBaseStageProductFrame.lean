module

public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
import all JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
import all JainFirst.Pairwise.OrdinaryStageBaseNormalizedJets

/-! The physical graph frame reads actual tangent vectors without radius
scaling, applies the SAME local physical frames, and divides their outputs
by the source normalization. Its inverse exactly matches normalized jets. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (δ : ℝ) (planes : V → Bool → ℝ → Submodule ℝ
      ((EuclideanSpace ℝ (Fin 2)) ×
        ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "X" => StripW1p δ (baseStripPlanes G φ planes) p
local notation "X₀" v:max => StripW1p δ (planes v) p
local notation "R" => vertexEndReadEquiv G φ
local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "L" => baseStripNormalizedSource G φ r hr δ planes p
local notation "Square" => (ChordInterval × ChordInterval)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The inverse physical frame is the local inverse frame applied to
exactly the same normalized raw-coordinate field. -/
theorem baseNormalizedFrame_inverseRead
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (frame : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (x : X) (z : ℝ × ℝ) (w : W) (v : V) :
    R ((baseStripNormalizedFrame G φ r hr δ planes p f frame x z).symm w) v =
      (frame v ((L) x v) z).symm ((A) w v) := by
  exact congrFun ((R).apply_symm_apply
    (fun v ↦ (frame v ((L) x v) z).symm ((A) w v))) v

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseNormalizedFrame_inverseRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseNormalizedFrame_inverseRead
