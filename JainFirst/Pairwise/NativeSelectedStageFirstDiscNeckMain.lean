module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckHomogeneous
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle

/-! # Original marked-node attachment and rectangular neck control

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "I₃" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval

variable {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
  {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)

include φ in
/-- The original physical radial neck converges to the retained principal
chord at the actual lower or upper boundary. -/
theorem physicalFirstDisc_radial_neck {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    P.PhysicalRadialNeckControl w (input.val (if upper then chordFinish else chordStart)) := by
  apply P.physicalRadialNeckControl_of_homogeneous w
  intro η hη
  obtain ⟨b, hb, _hb1, R, hR, hN⟩ := P.homogeneousSource_neck_small (φ := φ) w d hd hη
  exact ⟨b, hb, R, hR, hN⟩

include φ in
/-- The actual disc's marked value equals the original principal chord
at its physical boundary label. No node identity is assumed. -/
theorem physicalFirstDisc_marked_node {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    input.val (if upper then chordFinish else chordStart) = d.val 1 :=
  P.physicalFirstDisc_marked_node_of_radial w d hd (P.physicalFirstDisc_radial_neck (φ := φ) w d hd)

include φ in
/-- The genuine rectangular neck estimate for the original shifted source,
produced from its physical first disc and exact critical energy. -/
theorem physicalFirstDisc_neckControl {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) : P.PhysicalDiscNeckControl w d := by
  apply P.physicalFirstDisc_neckControl_of_radial w d hd
  rw [← P.physicalFirstDisc_marked_node (φ := φ) w d hd]
  exact P.physicalFirstDisc_radial_neck (φ := φ) w d hd

include φ in
/-- Attachment to the literal principal map at the retained compact-square
boundary point, without changing either map or choosing a new marked value. -/
theorem physicalFirstDisc_attachment {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    P.principalStrip.map (stripParameter P.point.re, chordParameter P.point.im) = d.val 1 := by
  rw [P.principalStrip_stationary]
  change input.val (chordParameter P.point.im) = d.val 1
  have htime : chordParameter P.point.im = (if upper then chordFinish else chordStart) := by
    rw [w.disc_point_im d hd]
    cases upper <;> norm_num [chordParameter, chordStart, chordFinish]
  rw [htime]
  exact P.physicalFirstDisc_marked_node (φ := φ) w d hd


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
