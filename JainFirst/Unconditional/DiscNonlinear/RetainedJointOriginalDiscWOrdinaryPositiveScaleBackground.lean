module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleSpatialJets
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureReadback
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryFinitePhysicalCoefficients

/-! The actual finite ordinary background of one fixed marked row is
jointly continuous at every positive scale, including closed-strip edges.
The transport is the already selected W transport, not a smooth reselection. -/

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
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "Point" => ℝ × ℝ
local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Φ" => RoundGraphSpatialFeature E
local notation "Bkg" => RoundGraphSpatialJetFeatures E × ℝ
local notation "U" => positiveScaleClosedStrip
local notation "b" => j.2.2.2
local notation "side" => j.2.2.1
local notation "B" => ((W.ordinary j.1).frames j.2)
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL j.1

/-- The exact fixed lift and unwound original marked disc, evaluated at
the variable-scale published physical insertion. -/
def jointPositiveScaleOrdinaryPrimary (p : ℝ × Point) : Φ :=
  let ζ := ordinaryMarkedInsertion b node p.1 p.2
  (p.2.2,(fun d ↦ ofLp (ordinaryUnwoundDisc b ζ d : Vec3)),fun d ↦ (B).fixedLift d ζ)

theorem contDiffOn_jointPositiveScaleOrdinaryPrimary :
    ContDiffOn ℝ ∞ (jointPositiveScaleOrdinaryPrimary W j node) U := by
  let η (p : ℝ × Point) : ℂ := ordinaryMarkedInsertion b node p.1 p.2
  have hη : ContDiffOn ℝ ∞ η U :=
    contDiffOn_const.mul (contDiffOn_jointPositiveScale_discCoordinate side node)
  have hD : MapsTo η U closedDisc := fun p hp ↦
    ordinaryMarkedInsertion_mapsTo b node (show 0 < p.1 from hp.1) hp.2
  have hRaw : ContDiffOn ℝ ∞
      (fun ζ : ℂ ↦ fun d : D ↦ ofLp (ordinaryUnwoundDisc b ζ d : Vec3)) closedDisc :=
    contDiffOn_pi.2 fun d ↦ by
      have hC : ContMDiffOn 𝓘(ℝ,ℂ) (𝓡 2) ∞ (fun ζ ↦ ordinaryUnwoundDisc b ζ d) closedDisc :=
        (contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun q : Pt ↦ q d)).comp_contMDiffOn
          (ordinaryUnwoundDisc_smooth b)
      exact (contMDiff_unitSphere_raw.comp_contMDiffOn hC).contDiffOn
  have hLift : ContDiffOn ℝ ∞ (fun ζ : ℂ ↦ fun d : D ↦ (B).fixedLift d ζ) closedDisc :=
    contDiffOn_pi.2 (B).fixedLift_smooth
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact ht.contDiffOn.prodMk ((hRaw.comp hη hD).prodMk (hLift.comp hη hD))

def jointPositiveScaleOrdinaryBackground (p : ℝ × Point) : Bkg :=
  let β := positiveScaleHeldSpatialJet (jointPositiveScaleOrdinaryPrimary W j node) p
  let a := faceSourceFactor side node p.1 p.2
  ((β.1,(a • β.2.1,a • β.2.2)),a)

theorem continuousOn_jointPositiveScaleOrdinaryBackground :
    ContinuousOn (jointPositiveScaleOrdinaryBackground W j node) U := by
  have hβ := continuousOn_positiveScaleHeldSpatialJet _
    (contDiffOn_jointPositiveScaleOrdinaryPrimary W j node)
  have ha := continuousOn_jointPositiveScale_faceSourceFactor side node
  exact (hβ.fst.prodMk
    ((ha.smul hβ.snd.fst).prodMk (ha.smul hβ.snd.snd))).prodMk ha

theorem jointPositiveScaleOrdinaryBackground_eq_actual
    (hw : StageWeight G φ P δ) {ε : ℝ} (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    jointPositiveScaleOrdinaryBackground W j node (ε,z) =
      ordinaryActualScaledBackground W j node ε hε z := by
  let m := ordinaryDiscFaceCore b node hε
  let T := (B).transport node ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T
  let k := jointPositiveScaleOrdinaryPrimary W j node
  have hχ : EqOn χ (fun q : Point ↦ k (ε,q)) Floer.closedStrip :=
    DiscSpliceCutoff.ordinary_native_feature_readback_fixedLift b
      (retainedNativeDiscAxes_hamiltonian hw j.2.1) (B).fixedLift node ε hε T
      ((B).matrix_readback node ε hε)
  have hD := fderivWithin_congr (𝕜 := ℝ) hχ (hχ hz)
  have hβ := positiveScaleHeldSpatialJet_eq_slice k
    (contDiffOn_jointPositiveScaleOrdinaryPrimary W j node) hε hz
  let a := faceSourceFactor side node ε z
  dsimp only [jointPositiveScaleOrdinaryBackground,ordinaryActualScaledBackground]
  rw [hβ]
  change ((k (ε,z),(a • fderivWithin ℝ (fun q : Point ↦ k (ε,q)) Floer.closedStrip z (1,0),
      a • fderivWithin ℝ (fun q : Point ↦ k (ε,q)) Floer.closedStrip z (0,1))),a) =
    ((χ z,(a • fderivWithin ℝ χ Floer.closedStrip z (1,0),
      a • fderivWithin ℝ χ Floer.closedStrip z (0,1))),a)
  rw [hχ hz,hD]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleOrdinaryPrimary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_jointPositiveScaleOrdinaryPrimary

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuousOn_jointPositiveScaleOrdinaryBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_jointPositiveScaleOrdinaryBackground

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleOrdinaryBackground_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointPositiveScaleOrdinaryBackground_eq_actual

end JainFirst.Unconditional.DiscNonlinear
