module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceJointPositiveScaleCoordinate
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeFeatureJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceFixedMidpoint
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscTrineActualTransport
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeFeatureJets

/-! For a fixed actual local-S face and node, reconstruct the three genuine
finite background variables on the closed strip using its already retained
rotation. The reference chord midpoint and the rotation lift are fixed before
varying the positive scale. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Point" => (ℝ × (ℝ × ℝ))
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) (node : ℝ)

/-- The actual finite features over the literal shared midpoint. -/
def jointPositiveScaleTrineFeatures (p : Point) : TrineSpatialFeatures :=
  nativeTrineFeatureReadout (x.val chordStart)
    (p.2.2, fun i ↦ R.fixedLift i (p.2.2, discCoordinate side node p.1 p.2))

theorem contDiffOn_jointPositiveScaleTrineFeatures :
    ContDiffOn ℝ ∞ (jointPositiveScaleTrineFeatures R node) positiveScaleClosedStrip := by
  have ht : ContDiff ℝ ∞ (fun p : Point ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  let g (p : Point) : ℝ × ℂ := (p.2.2, discCoordinate side node p.1 p.2)
  have hg : ContDiffOn ℝ ∞ g positiveScaleClosedStrip :=
    ht.contDiffOn.prodMk (contDiffOn_jointPositiveScale_discCoordinate side node)
  have hMap : MapsTo g positiveScaleClosedStrip K := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact discCoordinate_norm_le_one side node hp.1 hp.2
  have hR : ContDiffOn ℝ ∞ (fun p : Point ↦ fun i : Fin 3 ↦ R.fixedLift i (g p))
      positiveScaleClosedStrip :=
    contDiffOn_pi.2 fun i ↦ (R.fixedLift_smooth i).comp hg hMap
  exact (nativeTrineFeatureReadout (x.val chordStart)).contDiff.comp_contDiffOn
    (ht.contDiffOn.prodMk hR)

theorem jointPositiveScaleTrineFeatures_eq_actual
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip) :
    jointPositiveScaleTrineFeatures R node (ε,p) =
      trineSpatialResidualFeatureMap (TrineFace.preglue b node hε) (R.transport node ε hε) p := by
  let f : C(Sq,TrineProduct) := TrineFace.preglue b node hε
  let T := R.transport node ε hε
  let q : Sq := (stripParameter p.1, chordParameter p.2)
  have hf : f mid = x.val chordStart :=
    TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ
      (show TrineFace.Fibre F aL x side (trineNativeBoundaryMaslov side) from b) node hε
  have hBase : trineSpatialIndexedMap f mid = TrineReindex.toPi (x.val chordStart) :=
    (trineSpatialIndexedMap_apply f mid).trans (congrArg TrineReindex.toPi hf)
  have hMat : (fun i : Fin 3 ↦ R.fixedLift i (p.2, discCoordinate side node ε p)) = T.matrixMap q :=
    funext fun i ↦ (R.matrix_readback node ε hε i hp).symm
  have ht : (chordParameter p.2 : ℝ) = p.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hp)
  change nativeTrineFeatureReadout (x.val chordStart)
      (p.2, fun i ↦ R.fixedLift i (p.2, discCoordinate side node ε p)) =
    ((chordParameter p.2 : ℝ), ((fun i ↦ ofLp (trineSpatialIndexedMap f q i : Vec3)), T.matrixMap q))
  rw [hMat]
  apply Prod.ext ht.symm
  change ((fun i : Fin 3 ↦ (T.coords i).matrix q *ᵥ
      ofLp (TrineReindex.toPi (x.val chordStart) i : Vec3)), T.matrixMap q) =
    ((fun i : Fin 3 ↦ ofLp (trineSpatialIndexedMap f q i : Vec3)), T.matrixMap q)
  refine Prod.ext (funext fun i ↦ ?_) rfl
  have h := (T.coords i).transport q
  change (T.coords i).matrix q *ᵥ ofLp (trineSpatialIndexedMap f mid i : Vec3) =
    ofLp (trineSpatialIndexedMap f q i : Vec3) at h
  simpa only [hBase] using h

theorem jointPositiveScaleTrineFeatures_eq_exterior
    (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip)
    (hFar : 1/4 ≤ |p.1-node|) :
    jointPositiveScaleTrineFeatures R node (ε,p) =
      nativeTrineFeatureReadout (x.val chordStart) (p.2, fun _ ↦ 1) := by
  have hOne : (fun i : Fin 3 ↦ R.fixedLift i (p.2, discCoordinate side node ε p)) =
      fun _ ↦ 1 := funext fun i ↦
    (R.matrix_readback node ε hε i hp).symm.trans
      (R.matrix_identity_off_cutoff node ε hε i p hp hFar)
  unfold jointPositiveScaleTrineFeatures
  rw [hOne]

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineFeatures

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineFeatures_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineFeatures_eq_actual

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineFeatures_eq_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineFeatures_eq_exterior
