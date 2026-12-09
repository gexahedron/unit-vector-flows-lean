module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroEnergy
public import JainFirst.Pairwise.TrineSpatialZeroEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-! Actual scalar energy integrability of the same measured local-S
corrected zero. All geometric inputs are read from its original chart. -/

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

/-- The actual native energy density of a supplied measured zero is integrable. -/
theorem actual_trine_measured_zero_finite_energy
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured x side b node ε hε
    let X := FaceConformalW1p side node ε δ Q.native.chart.planes
    ∀ d : X, d ∈ Q.region → Q.equation d = 0 →
      IntegrableOn (stripDensity (F.data aL) (Q.map d)) Floer.openStrip := by
  let Q := W.trineMeasured x side b node ε hε
  let T := (W.trineFrames x side b).transport node ε hε
  let f := preglue b node hε
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  change ∀ d : X, d ∈ Q.region → Q.equation d = 0 → IntegrableOn (stripDensity (F.data aL) (Q.map d)) Floer.openStrip
  intro d hd hz
  let v := Q.sourceEquiv.symm d
  obtain ⟨_,_,hξ,hSmooth,_,hEq,_,_⟩ :=
    W.actual_trine_measured_zero_regular x side b node ε hε d hd hz
  have hδ : 0 < δ := Q.native.realized.2.2.2.1
  have hV : v ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hd
  have hTube : Q.native.tube.compactTube = trineSpatialCompactTube f T :=
    (W.trine x side b node ε hε).property.2.2.1
  have hMap : Q.native.tube.map 0 = f := (congrFun Q.native.map_eq 0).trans Q.native.centre_eq
  have hds := trine_face_native_corrected_longitudinal_memLp_two hεL hπ b node hε T
    Q.native.tube hTube hMap hδ v hV hξ
  have hEqMap : Q.native.tube.map v = Q.map d := congrFun Q.native.map_eq v
  rw [hEqMap] at hds
  exact trine_stripFiniteEnergy_of_longitudinal_memLp (D := F.data aL) (Q.map d) hSmooth hEq hds

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_finite_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_finite_energy
