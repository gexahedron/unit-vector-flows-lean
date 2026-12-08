module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-! Native finite-energy representation of the very same measured
local-S corrected zero, on the original retained chart. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

variable (W : RetainedJointOriginalDiscW P δ)

/-- Every actual completed original local-S zero has its same map as a
native finite energy strip for the retained real Hamiltonian datum. -/
theorem actual_trine_measured_zero_exists_strip
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured x side b node ε hε
    let X := FaceConformalW1p side node ε δ Q.native.chart.planes
    ∀ d : X, d ∈ Q.region → Q.equation d = 0 →
      ∃ u : Strip (F.data aL) x x, u.map = Q.map d := by
  let Q := W.trineMeasured x side b node ε hε
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  change ∀ d : X, d ∈ Q.region → Q.equation d = 0 → ∃ u : Strip (F.data aL) x x, u.map = Q.map d
  intro d hd hz
  obtain ⟨_,_,_,hSmooth,_,hEq,hTrace,hEnds⟩ :=
    W.actual_trine_measured_zero_regular x side b node ε hε d hd hz
  have hE := W.actual_trine_measured_zero_finite_energy hεL hπ x side b node ε hε d hd hz
  have hLower : ∀ s : ChordInterval, Q.map d (s,chordStart) ∈ globalTrine := by
    intro s
    simpa only [trineArcBrane_support,stripLabels,Bool.false_eq_true,ite_false]
      using hTrace false s
  have hUpper : ∀ s : ChordInterval, Q.map d (s,chordFinish) ∈ globalEquators := by
    intro s
    simpa only [trineArcBrane_support,stripLabels,eq_self,ite_true]
      using hTrace true s
  let u : Strip (F.data aL) x x := Floer.Strip.mk (Q.map d)
    (fun t ↦ (hEnds t).1) (fun t ↦ (hEnds t).2) hLower hUpper hSmooth hEq hE
  exact ⟨u,rfl⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_exists_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_exists_strip
