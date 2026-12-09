module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedNativeNodalAxisLift
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTraceRange
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWReference
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-! The finite marked correction on the exact ordinary W, including the
empty stage. Encode the old nodal chart's intrinsic tangent at the genuine
chord endpoint in one fixed exterior row. This neither alters the original
W norm nor uses the geometric converse for inverse tube coordinates. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (x : mixedStageChord G (P.data s) s) (side : Bool) (b : OrdinaryFaceFibre G φ P s x side)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Axis" => nativeDiscNeckAxisSpace G φ (stage := s) side
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B" => (if side then nativeStageBrane s else B₀)
local notation "c" => (show RetainedOrdinaryDiscCarrier P s from ⟨x,side,b⟩)
local notation "Z" => (ℝ × (Ioi (0 : ℝ) × (ℝ × ℝ)))
local notation "p₀" => (1, sideTime side)
local notation "q₀" => (show Z from (0,⟨1,one_pos⟩,p₀))
local notation "h₀" => (one_pos : (0 : ℝ) < 1)
local notation "m₀" => ordinaryDiscFaceCore b 0 h₀
local notation "Q₀" => ((W.ordinary s).rows c 0 1 h₀).val
local notation "ω" => (sphereProductForm_isSymplectic D).isNondegenerate

/-- Exact native frame from one fixed exterior point of the same W row.
The supplied y is the old nodal diagram's original disc evaluation base
point, not a newly selected representative or an evaluation at core -1. -/
def ordinaryWMarkedNodalReadout (y : (B).carrier) : (B).modelSpace →L[ℝ] Fibre :=
  markedNativeNodeReadout B y (stripMap ((Q₀).chart.map 0) p₀) ((Q₀).chart.frame 0 p₀)

/-- The original endpoint as an actual vector in this W's fixed native
plane. This uses the forward tangent iff of the literal Q.realized only,
not the nonlinear inverse-fibre trace converse. -/
theorem ordinaryWMarkedNodalReadout_range (y : (B).carrier)
    (hy : (B).embedding y = x.val (sideEndpoint side)) :
    (ordinaryWMarkedNodalReadout W s x side b y).range = (Q₀).chart.planes side 1 ∧
      Injective (ordinaryWMarkedNodalReadout W s x side b y) := by
  have hV : (B).Valid ω := by
    cases side
    · exact JainFirst.Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex
    · exact nativeStageBrane_valid s
  have hp : p₀ ∈ Floer.closedStrip := by
    change sideTime side ∈ Icc (0 : ℝ) 1
    cases side <;> simp [sideTime]
  have hFar : (1 : ℝ) / 4 ≤ |(1 : ℝ) - 0| := by norm_num
  have hC : chordParameter (sideTime side) = sideEndpoint side := by
    cases side
    · exact projIcc_left zero_le_one
    · exact projIcc_right zero_le_one
  have hf : stripMap (ordinaryPreglue b 0 h₀) p₀ = x.val (sideEndpoint side) :=
    (fibrePreglue_eq_chord_of_far ω b 0 h₀ hp hFar).trans
      (congrArg (fun t ↦ x.val t) hC)
  have hY : (B).embedding y = stripMap ((Q₀).chart.map 0) p₀ := by
    rw [(Q₀).centre_eq, hf]
    exact hy
  refine markedNativeNodeReadout_range B y _ _ hV hY ((Q₀).chart.planes side 1) ?_
  have hZero := (Q₀).zero_core
  obtain ⟨-, -, -, -, -, -, -, -, -, -,hl,hu,-⟩ := (Q₀).realized
  cases side
  · exact hl 0 hZero 1
  · exact hu 0 hZero 1

/-- Evaluate the same finite readback with its midpoint fixed by the
original chord. Fill in the actual W feature on the whole closed strip;
the exact trace-range assertion concerns only the attached edge. -/
def ordinaryWMarkedNodalAxes (q : Z) : Axis →L[ℝ] Fibre :=
  let m := ordinaryDiscFaceCore b q.1 q.2.1.property
  let T := ((W.ordinary s).frames c).transport q.1 q.2.1.val q.2.1.property
  nativeDiscNeckFeatureTrace G φ Aₓ m₀ side
    (mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T q.2.2)

theorem ordinaryWMarkedNodalAxes_range
    (hw : StageWeight G φ P δ) (node ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    (ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,(u,sideTime side))).range =
      (W.ordinaryMeasured s c node ε hε).native.chart.planes side u := by
  let m := ordinaryDiscFaceCore b node hε
  let T := ((W.ordinary s).frames c).transport node ε hε
  have hHam := retainedNativeDiscAxes_hamiltonian hw x
  have hM : m.straightened Aₓ (stripTransportMidpoint,stripTransportMidpoint) =
      (m₀).straightened Aₓ (stripTransportMidpoint,stripTransportMidpoint) :=
    (ordinaryDiscFace_straightened_transport_midpoint b hHam node hε).trans
      (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 h₀).symm
  have hTime : sideTime side = mixedStageCompatibleCoreSpatialTraceTime side := by
    cases side <;> rfl
  change (nativeDiscNeckFeatureTrace G φ Aₓ m₀ side
    (mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T (u,sideTime side))).range =
    (W.ordinaryMeasured s c node ε hε).native.chart.planes side u
  rw [← nativeDiscNeckFeatureTrace_eq_of_midpoint G φ Aₓ m side m₀ hM, hTime]
  exact (nativeDiscNeckFeatureTrace_range_at_edge G φ Aₓ m T side u).trans
    (congrFun (congrFun ((W.ordinary s).rows c node ε hε).property.2.1 side) u).symm

/-- One finite axis lift for the intrinsic nodal values of the retained
ordinary face, before any varying attaching node or positive scale.
The result is the actual trace lift needed by the supported nodal
subtraction, not a lift of arbitrary interior variations. -/
theorem exists_ordinaryWMarkedNodalAxisLift
    (hw : StageWeight G φ P δ) (y : (B).carrier)
    (hy : (B).embedding y = x.val (sideEndpoint side)) :
    let J := ordinaryWMarkedNodalReadout W s x side b y
    let U := ordinaryWMarkedNodalAxes W s x side b
    ∃ R : (B).modelSpace →L[ℝ] Axis,
      (U q₀).comp R = J ∧
      (∀ node ε (hε : 0 < ε) u v,
        U (node,⟨ε,hε⟩,(u,sideTime side)) (R v) ∈
          (W.ordinaryMeasured s c node ε hε).native.chart.planes side u) ∧
      ∀ q, ‖(U q).comp R - J‖ ≤ ‖U q - U q₀‖ * ‖R‖ := by
  let J := ordinaryWMarkedNodalReadout W s x side b y
  let U := ordinaryWMarkedNodalAxes W s x side b
  have hJ : J.range = (Q₀).chart.planes side 1 :=
    (ordinaryWMarkedNodalReadout_range W s x side b y hy).1
  have hB : (U q₀).range = (Q₀).chart.planes side 1 :=
    ordinaryWMarkedNodalAxes_range W s x side b hw 0 1 h₀ 1
  obtain ⟨R,hR,hMem,hNorm⟩ := exists_markedNativeNodalAxisLift J (U q₀) U (hJ.trans hB.symm)
  refine ⟨R,hR,?_,hNorm⟩
  intro node ε hε u v
  rw [← ordinaryWMarkedNodalAxes_range W s x side b hw node ε hε u]
  exact hMem (node,⟨ε,hε⟩,(u,sideTime side)) v

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkedNodalReadout_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkedNodalReadout_range

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkedNodalAxes_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryWMarkedNodalAxes_range

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryWMarkedNodalAxisLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryWMarkedNodalAxisLift
