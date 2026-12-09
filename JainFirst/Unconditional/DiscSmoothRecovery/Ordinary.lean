module

public import JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryCore
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-!
# Smoothness of every regional zero of the original ordinary W

The original measured state is transported only by its existing
`sourceEquiv`; its map, both full ends, positive weight and exact native
section remain the given ones.  Every stage, including the empty stage,
is covered.  A Newton inverse or a pre-existing native strip is not an input.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscSmoothRecovery

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise JainFirst.NativePairedCompletedZero
open DiscNonlinear NativeDiscFacePreglue OrdinaryStage SelectedWeight TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume : Measure Point).restrict Floer.openStrip

/-- The measured zero of the SAME retained W is classical, including
both boundary lines.  Its raw weighted jets and the original residual
are read back at that very state, not at a substituted representative. -/
theorem actual_ordinary_measured_zero_regular
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.ordinaryMeasured stage c node ε hε
    let X := FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes
    ∀ d : X, d ∈ Q.region → Q.equation d = 0 →
    let u := Q.sourceEquiv.symm d
    Q.sourceEquiv u = d ∧ d ∈ Q.core ∧
      ContDiffOn ℝ ∞ (Q.readValue d) Floer.closedStrip ∧
      ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (Q.map d)) Floer.closedStrip ∧
      (u.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν] stripJet δ (Q.readValue d) ∧
      (∀ z ∈ Floer.openStrip, stripResidual (P.data stage) (Q.map d) z = 0) ∧
      (∀ t : ChordInterval, Q.map d (chordStart,t) = c.1.val t ∧
        Q.map d (chordFinish,t) = c.1.val t) := by
  let Q := W.ordinaryMeasured stage c node ε hε
  let T := ((W.ordinary stage).frames c).transport node ε hε
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let a := retainedNativeDiscAxes G φ axes εL stage
  dsimp only
  intro d hd hz
  let u := Q.sourceEquiv.symm d
  have hP : Q.native.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ a m T :=
    ((W.ordinary stage).rows c node ε hε).property.2.1
  have hTube : Q.native.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a m T :=
    ((W.ordinary stage).rows c node ε hε).property.2.2.1
  have transport (p p' : Bool → ℝ → Submodule ℝ Fibre) (hp : p = p')
      (S₀ : SpatialStripTube Iₛ (M := D → UnitSphere) δ p) :
      ∃ S : SpatialStripTube Iₛ (M := D → UnitSphere) δ p',
        HEq S₀ S ∧ S.compactTube = S₀.compactTube := by
    subst p'
    exact ⟨S₀,HEq.rfl,rfl⟩
  obtain ⟨S,hS,hSTube⟩ := transport _ _ hP Q.native.tube
  have hH := retainedNativeDiscAxes_hamiltonian hw c.1
  have hRegS := ordinary_native_tube_zero_regular G φ (P.data stage) a m T S
    (hSTube.trans hTube) hH hw.1.le
  have hRegQ : NativeOrdinaryTubeZeroRegularity G φ stage (P.data stage) Q.native.tube :=
    NativeOrdinaryTubeZeroRegularity.of_heq G φ stage (P.data stage) hP hS hRegS
  have hu : u ∈ Q.native.chart.region := hd
  have huS : u ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hu
  have hu0 : Q.native.chart.sectionMap u = 0 := (Q.equation_eq_zero_iff_native d).1 hz
  have hWeak := Q.native.weak_section u hu
  rw [hu0] at hWeak
  have hMap : Q.native.tube.map u = Q.map d := congrFun Q.native.map_eq u
  have hTrace (side : Bool) (s : ℝ) :
      stripMap (Q.native.tube.map u) (s,if side then 1 else 0) ∈
        range (SelectedStageZero.boundaryEmbedding G φ stage side) := by
    rw [hMap]
    have h := Q.map_original_boundary hd side s
    cases side
    · exact h
    · exact h
  obtain ⟨hξ,hSmooth,hRaw,hCore,hEq⟩ :=
    hRegQ u huS (hWeak.symm.trans (Lp.coeFn_zero _ _ _)) hTrace
  have hCoreQ : d ∈ Q.core := by
    change u ∈ Q.native.chart.core
    rw [← Q.native.core_eq]
    exact hCore
  rw [hMap] at hSmooth hEq
  exact ⟨Q.sourceEquiv.apply_symm_apply d,hCoreQ,hξ,hSmooth,hRaw,hEq,Q.map_ends d⟩

end JainFirst.Unconditional.DiscSmoothRecovery
