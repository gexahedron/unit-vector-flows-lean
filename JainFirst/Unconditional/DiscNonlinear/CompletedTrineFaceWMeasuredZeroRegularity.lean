module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroRecovery
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip

/-! Every regional zero of the actual original local-S W section is
classical on the complete closed strip, in its very same physical tube.
The measured state, native state, raw jets and both original labels
are retained. No inverse or smooth zero is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Pt).restrict Floer.openStrip)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

variable (W : RetainedJointOriginalDiscW P δ)

/-- Smoothness and the classical Hamiltonian equation for each genuine
weak correction in the original local-S chart. The return map is
literally the original compactified map of that measured state. -/
theorem actual_trine_measured_zero_regular
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured x side b node ε hε
    let X := FaceConformalW1p side node ε δ Q.native.chart.planes
    ∀ d : X, d ∈ Q.region → Q.equation d = 0 →
    let u := Q.sourceEquiv.symm d
    Q.sourceEquiv u = d ∧ d ∈ Q.core ∧
      ContDiffOn ℝ ∞ (Q.readValue d) Floer.closedStrip ∧
      ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap (Q.map d)) Floer.closedStrip ∧
      (u.val : Pt → E₃ × E₃ × E₃) =ᵐ[ν] stripJet δ (Q.readValue d) ∧
      (∀ z ∈ Floer.openStrip, stripResidual (F.data aL) (Q.map d) z = 0) ∧
      (∀ edge : Bool, ∀ s : ChordInterval,
        Q.map d (s,if edge then chordFinish else chordStart) ∈ (trineArcBrane edge).support) ∧
      (∀ t : ChordInterval, Q.map d (chordStart,t) = x.val t ∧
        Q.map d (chordFinish,t) = x.val t) := by
  let Q := W.trineMeasured x side b node ε hε
  let T := (W.trineFrames x side b).transport node ε hε
  let f := preglue b node hε
  let D := F.data aL
  dsimp only
  intro d hd hz
  let u := Q.sourceEquiv.symm d
  have hδ : 0 ≤ δ := (Q.native.realized.2.2.2.1).le
  obtain ⟨hP,_,hTube,S,hS,_⟩ := (W.trine x side b node ε hε).property
  obtain ⟨_,hK,_,_⟩ := literal_tube_pair_eq Q.native.tube S hP hS D (0,0) 0
  have hTubeS : S.compactTube = trineSpatialCompactTube f T := hK.symm.trans hTube
  have hRegS : NativeTrineTubeZeroRegularity D S :=
    trine_face_native_tube_zero_regular f T (preglue_smooth b node hε) S hTubeS hδ
  have hRegQ : NativeTrineTubeZeroRegularity D Q.native.tube :=
    NativeTrineTubeZeroRegularity.of_heq hP hS hRegS
  have hu : u ∈ Q.native.chart.region := hd
  have huS : u ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hu
  have hu0 : Q.native.chart.sectionMap u = 0 := (Q.equation_eq_zero_iff_native d).1 hz
  have hWeak := Q.native.weak_section u hu
  rw [hu0] at hWeak
  have hMap : Q.native.tube.map u = Q.map d := congrFun Q.native.map_eq u
  have hTrace (edge : Bool) (s : ℝ) :
      stripMap (Q.map d) (s,if edge then 1 else 0) ∈ (trineArcBrane edge).support := by
    have ht := Q.map_original_boundary hd edge s
    cases edge
    · exact ht
    · exact ht
  have hTraceS (edge : Bool) (s : ℝ) :
      stripMap (Q.native.tube.map u) (s,if edge then 1 else 0) ∈ (trineArcBrane edge).support := by
    rw [hMap]
    exact hTrace edge s
  obtain ⟨hξ,hSmooth,hRaw,hCore,hEq⟩ := hRegQ u huS
    (hWeak.symm.trans (Lp.coeFn_zero _ _ _)) hTraceS
  have hCoreQ : d ∈ Q.core := by
    change u ∈ Q.native.chart.core
    rw [← Q.native.core_eq]
    exact hCore
  rw [hMap] at hSmooth hEq
  have hLabel (edge : Bool) (s : ChordInterval) :
      Q.map d (s,if edge then chordFinish else chordStart) ∈ (trineArcBrane edge).support := by
    let K : Set ChordInterval := {p | Q.map d (p,if edge then chordFinish else chordStart) ∈
      (trineArcBrane edge).support}
    have hK : IsClosed K := (trineArcBrane_isCompact edge).isClosed.preimage
      ((Q.map d).continuous.comp (continuous_id.prodMk continuous_const))
    have hRange : range stripParameter ⊆ K := by
      rintro _ ⟨s,rfl⟩
      change Q.map d (stripParameter s,if edge then chordFinish else chordStart) ∈
        (trineArcBrane edge).support
      have ht := hTrace edge s
      cases edge <;> simpa [stripMap,chordParameter] using ht
    exact closure_minimal hRange hK (Native.Slice.Block.denseRange_stripParameter s)
  exact ⟨Q.sourceEquiv.apply_symm_apply d,hCoreQ,hξ,hSmooth,hRaw,hEq,hLabel,Q.map_ends d⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular
