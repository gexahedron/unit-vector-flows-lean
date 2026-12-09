module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleFeatures
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjection
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjection
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineSpatialIndexAxisGram
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! The compact trine boundary projector is constructed in a fixed Hilbert
readout from the literal finite boundary axes. The readout is held fixed
while the original positive scale varies. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeDiscFacePreglue _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "V" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => (Fin 3 → ℝ)
local notation "Endo" => V →L[ℝ] V
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "τ" j:max => (if j then (1 : ℝ) else 0)
attribute [local instance] complexEuclideanRealInnerProduct

/-- Here the edge coordinate is fixed, so the scale/longitudinal
parameter domain is open. Smoothness includes the true two physical edges. -/
abbrev positiveScaleEdge : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ

private theorem closedStrip_edge_at (j : Bool) (s : ℝ) :
    (s, τ j) ∈ Floer.closedStrip := by
  cases j <;> norm_num [Floer.closedStrip]

private theorem chordParameter_edge_eq (j : Bool) : chordParameter (τ j) = edge j := by
  cases j
  · exact projIcc_left zero_le_one
  · exact projIcc_right zero_le_one

private theorem trineSpatialResidualAmbient_eq_of_midpoint
    (f g : C(Sq,TrineProduct)) (h : f mid = g mid) :
    trineSpatialResidualAmbient f = trineSpatialResidualAmbient g := by
  funext p
  unfold trineSpatialResidualAmbient
  rw [trineSpatialAmbientFeature_eq_of_midpoint f g h]

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) (node : ℝ)
  (ε₀ : ℝ) (hε₀ : 0 < ε₀) (e : V ≃L[ℝ] H)

variable (hεL : 0 < εL) (hπ : εL < Real.pi)

local notation "f₀" => TrineFace.preglue b node hε₀

include hεL hπ in
private theorem positiveScale_actualSameMidpoint (ε : ℝ) (hε : 0 < ε) :
    (TrineFace.preglue b node hε) mid = f₀ mid := by
  let b₀ := (show TrineFace.Fibre F aL x side (trineNativeBoundaryMaslov side) from b)
  exact (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b₀ node hε).trans
    (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b₀ node hε₀).symm

/-- The three true boundary velocity columns in the same fixed Hilbert
space, obtained by the native Gram inverse with the same midpoint. -/
def jointPositiveScaleTrineAxisFrame (j : Bool) (p : ℝ × ℝ) : R₃ →L[ℝ] H :=
  e.toContinuousLinearMap.comp
    (trineSpatialIndexAxisGram f₀ (trineSpatialBoundaryVelocity j)
      (jointPositiveScaleTrineFeatures R node (p.1,p.2,τ j)))

private theorem trineFace_preglue_compact_edges (ε : ℝ) (hε : 0 < ε)
    (j : Bool) (t : ChordInterval) :
    TrineFace.preglue b node hε (t, edge j) ∈ (trineArcBrane j).support := by
  rw [trineArcBrane_support]
  cases j
  · exact fibrePreglue_atLower isSymplectic_trineProductForm.isNondegenerate b node hε t
  · exact fibrePreglue_atUpper isSymplectic_trineProductForm.isNondegenerate b node hε t

include hεL hπ in
private theorem positiveScale_feature_mem_gram (j : Bool) (p : ℝ × ℝ) (hp : p ∈ positiveScaleEdge) :
    jointPositiveScaleTrineFeatures R node (p.1,p.2,τ j) ∈ trineSpatialIndexGramDomain f₀ := by
  let f := TrineFace.preglue b node hp.1
  let T := R.transport node p.1 hp.1
  have hEq := trineSpatialResidualAmbient_eq_of_midpoint f f₀
    (positiveScale_actualSameMidpoint (b := b) node ε₀ hε₀ hεL hπ p.1 hp.1)
  rw [jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ p.1 hp.1 _ (closedStrip_edge_at j p.2)]
  change (trineSpatialFeatures f T (stripParameter p.2, chordParameter (τ j)), (0 : V)) ∈
    trineSpatialResidualDomain f₀
  simp only [trineSpatialResidualDomain, ← hEq]
  exact trineSpatialFeatures_mem_indexGramDomain f T (stripParameter p.2, chordParameter (τ j))

include hεL hπ in
theorem contDiffOn_jointPositiveScaleTrineAxisFrame (j : Bool) :
    ContDiffOn ℝ ∞ (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j) positiveScaleEdge := by
  let i (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1,p.2,τ j)
  have hi : ContDiff ℝ ∞ i := by fun_prop
  have hI : MapsTo i positiveScaleEdge positiveScaleClosedStrip :=
    fun p hp ↦ ⟨hp.1,closedStrip_edge_at j p.2⟩
  have hB := (contDiffOn_jointPositiveScaleTrineFeatures R node).comp hi.contDiffOn hI
  have hA := (contDiffOn_trineSpatialIndexAxisGram f₀ (trineSpatialBoundaryVelocity j)
    (contDiff_trineSpatialBoundaryVelocity j)).comp hB
    (fun p hp ↦ positiveScale_feature_mem_gram R node ε₀ hε₀ hεL hπ j p hp)
  exact contDiffOn_const.clm_comp hA

include hεL hπ in
theorem jointPositiveScaleTrineAxisFrame_eq_actual (j : Bool) (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s) =
      trineSpatialGluingTraceProjectionFrame (TrineFace.preglue b node hε)
        (R.transport node ε hε) e j (stripParameter s) := by
  let f := TrineFace.preglue b node hε
  let T := R.transport node ε hε
  have hEq := trineSpatialResidualAmbient_eq_of_midpoint f f₀
    (positiveScale_actualSameMidpoint (b := b) node ε₀ hε₀ hεL hπ ε hε)
  unfold jointPositiveScaleTrineAxisFrame
  rw [jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ ε hε _ (closedStrip_edge_at j s)]
  change e.toContinuousLinearMap.comp (trineSpatialIndexAxisGram f₀ (trineSpatialBoundaryVelocity j)
      (trineSpatialFeatures f T (stripParameter s, chordParameter (τ j)))) =
    trineSpatialGluingTraceProjectionFrame f T e j (stripParameter s)
  rw [chordParameter_edge_eq]
  unfold trineSpatialGluingTraceProjectionFrame trineSpatialIndexAxisGram trineSpatialResidualRead
  rw [hEq]

include hεL hπ in
theorem jointPositiveScaleTrineAxisFrame_range_and_injective (j : Bool) (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range =
      (trineSpatialPlanes (TrineFace.preglue b node hε) (R.transport node ε hε)
        (TrineFace.preglue_edges b node hε) j s).map e.toLinearMap ∧
      Injective (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)) := by
  rw [jointPositiveScaleTrineAxisFrame_eq_actual R node ε₀ hε₀ e hεL hπ j ε hε s]
  exact trineSpatialGluingTraceProjectionFrame_range_and_injective
    (TrineFace.preglue b node hε) (R.transport node ε hε) e
    (trineFace_preglue_compact_edges (b := b) node ε hε) j (stripParameter s)

theorem jointPositiveScaleTrineAxisFrame_eq_exterior (j : Bool) (ε : ℝ) (hε : 0 < ε) (s : ℝ)
    (hs : 1/4 ≤ |s-node|) :
    jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s) =
      e.toContinuousLinearMap.comp (trineSpatialIndexAxisGram f₀
        (trineSpatialBoundaryVelocity j) (nativeTrineFeatureReadout (x.val chordStart)
          (τ j, fun _ ↦ 1))) := by
  unfold jointPositiveScaleTrineAxisFrame
  rw [jointPositiveScaleTrineFeatures_eq_exterior R node ε hε _ (closedStrip_edge_at j s) hs]

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineAxisFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineAxisFrame

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_eq_actual

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_range_and_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_range_and_injective

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_eq_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineAxisFrame_eq_exterior
