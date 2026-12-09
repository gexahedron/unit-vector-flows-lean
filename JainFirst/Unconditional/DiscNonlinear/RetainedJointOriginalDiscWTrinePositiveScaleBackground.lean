module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleSpatialJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleFeatures
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePhysicalCoefficientReadback

/-! The actual local-S finite coefficient input at positive scale.
The same fixed marked face and retained rotation read both physical
spatial jets; only the existing conformal source factor scales them.
This is a coefficient readback, not a change of source frames. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => (ℝ × ℝ)
local notation "b" => j.2.2
local notation "side" => j.2.1
local notation "R" => (W.trineFrames j.1 j.2.1 j.2.2)
local notation "U" => positiveScaleClosedStrip

/-- The same local-S finite background, in its actual scale-first order. -/
def jointPositiveScaleTrineBackground (p : ℝ × Point) : ℝ × TrineSpatialJetFeatures :=
  let jχ := positiveScaleHeldSpatialJet (jointPositiveScaleTrineFeatures R node) p
  let a := faceSourceFactor side node p.1 p.2
  (a,(jχ.1,(a • jχ.2.1,a • jχ.2.2)))

theorem continuousOn_jointPositiveScaleTrineBackground :
    ContinuousOn (jointPositiveScaleTrineBackground W j node) U := by
  have hχ := continuousOn_positiveScaleHeldSpatialJet _
    (contDiffOn_jointPositiveScaleTrineFeatures R node)
  have ha := continuousOn_jointPositiveScale_faceSourceFactor side node
  exact ha.prodMk (hχ.fst.prodMk
    ((ha.smul hχ.snd.fst).prodMk (ha.smul hχ.snd.snd)))

/-- Exact original all-positive-scale readback, on both closed edges. -/
theorem jointPositiveScaleTrineBackground_eq_actual
    (hεL : 0 < εL) (hπ : εL < Real.pi) {ε : ℝ} (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    jointPositiveScaleTrineBackground W j node (ε,z) =
      trineActualScaledBackground W j node ε hε z := by
  let f := TrineFace.preglue b node hε
  let T := (R).transport node ε hε
  let χ := trineSpatialResidualFeatureMap f T
  let k := jointPositiveScaleTrineFeatures R node
  have hχ : EqOn χ (fun q : Point ↦ k (ε,q)) Floer.closedStrip :=
    fun q hq ↦ (jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ ε hε q hq).symm
  have hD := fderivWithin_congr (𝕜 := ℝ) hχ (hχ hz)
  have hβ := positiveScaleHeldSpatialJet_eq_slice k
    (contDiffOn_jointPositiveScaleTrineFeatures R node) hε hz
  let a := faceSourceFactor side node ε z
  dsimp only [jointPositiveScaleTrineBackground,trineActualScaledBackground,scaled_trine_native_feature]
  rw [hβ]
  change (a,(k (ε,z),(a • fderivWithin ℝ (fun q : Point ↦ k (ε,q)) Floer.closedStrip z (1,0),
      a • fderivWithin ℝ (fun q : Point ↦ k (ε,q)) Floer.closedStrip z (0,1)))) =
    (a,(χ z,(a • fderivWithin ℝ χ Floer.closedStrip z (1,0),
      a • fderivWithin ℝ χ Floer.closedStrip z (0,1))))
  rw [hχ hz,hD]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuousOn_jointPositiveScaleTrineBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_jointPositiveScaleTrineBackground

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineBackground_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointPositiveScaleTrineBackground_eq_actual

end JainFirst.Unconditional.DiscNonlinear
