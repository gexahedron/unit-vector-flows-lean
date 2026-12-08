module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceJointPositiveScaleCoordinate
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-! Joint positive-scale first spatial jets, with scale held fixed in the
two actual physical differentiations. This includes the two closed-strip
edges and does not claim differentiability of a completed equation. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeDiscFacePreglue TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => ℝ × ℝ
local notation "U" => positiveScaleClosedStrip

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only the two spatial slots of the joint derivative are read. -/
def positiveScaleHeldSpatialJet (f : ℝ × Point → Z) (p : ℝ × Point) : Z × (Z × Z) :=
  (f p,(fderivWithin ℝ f U p (0,(1,0)),fderivWithin ℝ f U p (0,(0,1))))

theorem continuousOn_positiveScaleHeldSpatialJet (f : ℝ × Point → Z)
    (hf : ContDiffOn ℝ ∞ f U) : ContinuousOn (positiveScaleHeldSpatialJet f) U := by
  have hUD : UniqueDiffOn ℝ U := (uniqueDiffOn_Ioi (0 : ℝ)).prod uniqueDiffOn_closedStrip
  have hD := hf.continuousOn_fderivWithin hUD (by simp)
  have hs : ContinuousOn (fun p : ℝ × Point ↦ fderivWithin ℝ f U p (0,(1,0))) U :=
    hD.clm_apply continuousOn_const
  have ht : ContinuousOn (fun p : ℝ × Point ↦ fderivWithin ℝ f U p (0,(0,1))) U :=
    hD.clm_apply continuousOn_const
  exact hf.continuousOn.prodMk (hs.prodMk ht)

/-- On the actual closed strip these are exactly the derivatives of
the slice with the scale fixed, not full derivative slots in a new model. -/
theorem positiveScaleHeldSpatialJet_eq_slice (f : ℝ × Point → Z) (hf : ContDiffOn ℝ ∞ f U)
    {ε : ℝ} (hε : 0 < ε) {z : Point} (hz : z ∈ Floer.closedStrip) :
    positiveScaleHeldSpatialJet f (ε,z) =
      (f (ε,z),(fderivWithin ℝ (fun w : Point ↦ f (ε,w)) Floer.closedStrip z (1,0),
        fderivWithin ℝ (fun w : Point ↦ f (ε,w)) Floer.closedStrip z (0,1))) := by
  let i (w : Point) : ℝ × Point := (ε,w)
  let L : Point →L[ℝ] ℝ × Point :=
    (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Point)
  have hi : HasFDerivAt i L z := (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)
  have hMap : MapsTo i Floer.closedStrip U := fun _ hw ↦ ⟨hε,hw⟩
  have hF := (hf.differentiableOn (by simp) (i z) (hMap hz)).hasFDerivWithinAt
  have hS := (hF.comp z hi.hasFDerivWithinAt hMap).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  change fderivWithin ℝ (fun w : Point ↦ f (ε,w)) Floer.closedStrip z =
    (fderivWithin ℝ f U (ε,z)).comp L at hS
  unfold positiveScaleHeldSpatialJet
  rw [hS]
  rfl

/-- Joint continuity of the literal source scale, including both edges.
This argument needs no uniformly positive lower bound as ε approaches zero. -/
theorem continuousOn_jointPositiveScale_faceSourceFactor (side : Bool) (node : ℝ) :
    ContinuousOn (fun p : ℝ × Point ↦ faceSourceFactor side node p.1 p.2) U := by
  let z (p : ℝ × Point) : ℂ := sideCoordinate side node p.2
  have hz : Continuous z := ((sideCoordinate_contDiff side node).continuous).comp continuous_snd
  have hCut : Continuous (fun p : ℝ × Point ↦ insertionCutoff (z p)) :=
    insertionCutoff_contDiff.continuous.comp hz
  have hRad : Continuous (fun p : ℝ × Point ↦ radialRadius p.1 (z p)) :=
    ((continuous_fst.pow 2).add (hz.norm.pow 2)).sqrt
  have hDen : Continuous (fun p : ℝ × Point ↦ 1+radialRadius p.1 (z p)) :=
    continuous_const.add hRad
  have hn (p : ℝ × Point) (hp : p ∈ U) : 1+radialRadius p.1 (z p) ≠ 0 := by
    linarith [radialRadius_pos hp.1 (z p)]
  exact continuousOn_const.sub (hCut.continuousOn.div hDen.continuousOn hn)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuousOn_positiveScaleHeldSpatialJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_positiveScaleHeldSpatialJet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.positiveScaleHeldSpatialJet_eq_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveScaleHeldSpatialJet_eq_slice

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuousOn_jointPositiveScale_faceSourceFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_jointPositiveScale_faceSourceFactor

end JainFirst.Unconditional.DiscNonlinear
