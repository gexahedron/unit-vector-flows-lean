module

public import JainFirst.Unconditional.DiscSmoothRecovery.Main

/-!
# Original disc-correction contract consumers

The states below are the projections of any one supplied correction family.
Only its actual region and zero clauses are used. No family is constructed,
no zero is replaced, and no new radius, frame, norm or equation is introduced.
All ordinary stages and both original local-S sides are covered at every
positive scale in that same family's range.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscSmoothRecovery.Consumer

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

/-- The literal ordinary maps of any supplied regional-zero family are
smooth throughout its original positive scale range. Node assignments and
the entire family of states are fixed before the scale is specialized. -/
theorem original_ordinary_correction_maps_smooth
    (W : RetainedJointOriginalDiscW P δ) (hw : SelectedWeight.StageWeight G φ P δ)
    (nodes : ∀ s : Finset E, RetainedOrdinaryDiscCarrier P s → ℝ)
    (εC : ℝ)
    (states : ∀ (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
      (ε : ℝ) (hε : 0 < ε) (_hC : ε ≤ εC),
      FaceConformalW1p c.2.1 (nodes s c) ε δ
        (W.ordinaryMeasured s c (nodes s c) ε hε).native.chart.planes)
    (hregion : ∀ s c ε hε hC,
      states s c ε hε hC ∈ (W.ordinaryMeasured s c (nodes s c) ε hε).region)
    (hzero : ∀ s c ε hε hC,
      (W.ordinaryMeasured s c (nodes s c) ε hε).equation (states s c ε hε hC) = 0) :
    ∀ s c ε hε hC,
      ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
        (stripMap ((W.ordinaryMeasured s c (nodes s c) ε hε).map (states s c ε hε hC)))
        Floer.closedStrip := by
  intro s c ε hε hC
  exact ordinary_regional_zero_smooth W hw s c (nodes s c) ε hε
    (states s c ε hε hC) (hregion s c ε hε hC) (hzero s c ε hε hC)

/-- The identical conclusion for the original local-S carrier, preserving
both labels, all full chords, the same nodes and the supplied states. -/
theorem original_trine_correction_maps_smooth
    (W : RetainedJointOriginalDiscW P δ)
    (nodes : ∀ (x : SCh) (side : Bool), RetainedOriginalTrineFaceFibre F aL x side → ℝ)
    (εC : ℝ)
    (states : ∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
      (ε : ℝ) (hε : 0 < ε) (_hC : ε ≤ εC),
      FaceConformalW1p side (nodes x side b) ε δ
        (W.trineMeasured x side b (nodes x side b) ε hε).native.chart.planes)
    (hregion : ∀ x side b ε hε hC,
      states x side b ε hε hC ∈
        (W.trineMeasured x side b (nodes x side b) ε hε).region)
    (hzero : ∀ x side b ε hε hC,
      (W.trineMeasured x side b (nodes x side b) ε hε).equation
        (states x side b ε hε hC) = 0) :
    ∀ x side b ε hε hC,
      ContMDiffOn 𝓘(ℝ,Point) I₃ ∞
        (stripMap ((W.trineMeasured x side b (nodes x side b) ε hε).map
          (states x side b ε hε hC))) Floer.closedStrip := by
  intro x side b ε hε hC
  exact trine_regional_zero_smooth W x side b (nodes x side b) ε hε
    (states x side b ε hε hC) (hregion x side b ε hε hC) (hzero x side b ε hε hC)

/-- Explicit base-stage instance: no nonempty-stage premise is hidden
in the original ordinary theorem or its region and equation hypotheses. -/
theorem original_empty_stage_zero_smooth
    (W : RetainedJointOriginalDiscW P δ) (hw : SelectedWeight.StageWeight G φ P δ)
    (c : RetainedOrdinaryDiscCarrier P ∅) (node ε : ℝ) (hε : 0 < ε)
    (d : FaceConformalW1p c.2.1 node ε δ
      (W.ordinaryMeasured ∅ c node ε hε).native.chart.planes)
    (hregion : d ∈ (W.ordinaryMeasured ∅ c node ε hε).region)
    (hzero : (W.ordinaryMeasured ∅ c node ε hε).equation d = 0) :
    ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
      (stripMap ((W.ordinaryMeasured ∅ c node ε hε).map d)) Floer.closedStrip := by
  exact ordinary_regional_zero_smooth W hw ∅ c node ε hε d hregion hzero

end JainFirst.Unconditional.DiscSmoothRecovery.Consumer
