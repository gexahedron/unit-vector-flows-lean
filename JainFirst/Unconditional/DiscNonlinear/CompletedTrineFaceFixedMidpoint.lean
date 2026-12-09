module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledActualTransportCore
public import JainFirst.Floer.StripParameterInverse

/-! The actual native local-S preglue has one physical midpoint for
all real insertion nodes, all positive scales and every original face
at the same original chord. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

theorem preglue_spatial_midpoint_eq_original_chord
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    preglue b node hε (stripTransportMidpoint,stripTransportMidpoint) = x.val chordStart := by
  obtain ⟨ξ, _, hξF, hξE, _⟩ := exists_compactified_actual_discCoordinate upper node hε
  let m := stripTransportMidpoint
  have hm : (m : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num [m, stripTransportMidpoint]
  have hS := stripParameter_finiteStripParameter m hm
  have hOne : ξ (m,m) = 1 := by
    rw [congrArg (fun r ↦ ξ (r,m)) hS.symm, hξF]
    exact discCoordinate_eq_one_at_middle_time upper node ε (finiteStripParameter m)
  change preglue b node hε (m,m) = _
  rw [preglue_eq_flow_of_compact_native_marked_disc b node hε ξ hξF hξE, hOne,
    fixedNativeMarkedDisc_one,
    chordFlow_from_side (F.data a) isSymplectic_trineProductForm.isNondegenerate x upper m]
  exact chord_constant hεL hπ m

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_spatial_midpoint_eq_original_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_spatial_midpoint_eq_original_chord
