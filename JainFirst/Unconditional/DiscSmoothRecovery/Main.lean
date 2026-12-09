module

public import JainFirst.Unconditional.DiscSmoothRecovery.Ordinary
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity

/-!
# Smoothness of the same original measured disc-face zeros

Every regional zero of the retained equation is smooth on the closed strip.
The statements keep the original measured source and its literal tube map.
They apply pointwise to any coherent correction family; existence, continuity,
uniqueness and estimates for that family remain separate obligations.

The local-S bootstrap is the previously published theorem
`RetainedJointOriginalDiscW.actual_trine_measured_zero_regular`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscSmoothRecovery

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise DiscNonlinear
open NativeDiscFacePreglue OrdinaryStage TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Point" => ℝ × ℝ
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "SCh" => HamiltonianChord (F.data aL) TrineAmbient.globalTrine TrineAmbient.globalEquators

/-- Every ordinary regional zero is smooth on the complete closed strip,
including the empty stage, in the SAME retained physical tube. -/
theorem ordinary_regional_zero_smooth
    (W : RetainedJointOriginalDiscW P δ) (hw : SelectedWeight.StageWeight G φ P δ)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.ordinaryMeasured s c node ε hε
    ∀ d : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
      d ∈ Q.region → Q.equation d = 0 →
      ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (Q.map d)) Floer.closedStrip := by
  dsimp only
  intro d hd hz
  exact (actual_ordinary_measured_zero_regular W hw s c node ε hε d hd hz).2.2.2.1

/-- Every original local-S regional zero is smooth on the complete closed
strip. This reuses the established local-S bootstrap without changing its map. -/
theorem trine_regional_zero_smooth
    (W : RetainedJointOriginalDiscW P δ)
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured x side b node ε hε
    ∀ d : FaceConformalW1p side node ε δ Q.native.chart.planes,
      d ∈ Q.region → Q.equation d = 0 →
      ContMDiffOn 𝓘(ℝ,Point) I₃ ∞ (stripMap (Q.map d)) Floer.closedStrip := by
  dsimp only
  intro d hd hz
  exact (W.actual_trine_measured_zero_regular x side b node ε hε d hd hz).2.2.2.1

end JainFirst.Unconditional.DiscSmoothRecovery
