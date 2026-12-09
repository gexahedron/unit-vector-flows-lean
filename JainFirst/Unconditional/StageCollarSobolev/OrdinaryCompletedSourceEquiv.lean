module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryRetainedState
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCompletedState

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
  {Cs : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Cs) (b : AllStageBrokenConfigurations G φ P)
  (R : ℝ) (hR : C.family.threshold ≤ R) (d : PolygonDomain 1)

local notation "B" => C.family.preglue b R hR
local notation "W" => retainedFrames G φ hw b.left.val b.right.val
local notation "pNeck" => (⟨R, (C.family.frames_start_le b).trans hR⟩ : NeckRay W)
local notation "Proj" => literalCoefficientState W pNeck
local notation "C₀" => (B).coefficientSection
local notation "b₀" => ordinaryRetainedCoefficientState C b R hR
local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ (B).auxiliaryAxes
  (FullPhysicalPreglue.core G ((B).construction.physical G φ P)) (B).transport
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Jets" => Fibre × Fibre × Fibre

/-- Compose the literal projection from the original correction space with
the exact completed unary source equivalence; no source is reselected. -/
def ordinaryOriginalCompletedSource :
    StripW1p δ (literalPlanes W pNeck) 4 ≃L[ℝ]
      PolygonW1p (originalUnarySobolevData d δ) d (unaryPolygonPlanes d Planes) 4 := by
  let e₀ : StripW1p δ (literalPlanes W pNeck) 4 ≃L[ℝ] StripW1p δ Planes 4 := Proj
  let e₁ : StripW1p δ Planes 4 ≃L[ℝ]
      PolygonW1p (originalUnarySobolevData d δ) d (unaryPolygonPlanes d Planes) 4 :=
    unarySobolevSourceEquiv d hw.1.le Planes 4
  exact e₀.trans e₁

theorem ordinaryOriginalCompletedSource_norms
    (w : StripW1p δ (literalPlanes W pNeck) 4) :
    let e := ordinaryOriginalCompletedSource C b R hR d
    Real.exp (-(2 * δ)) * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖w‖ := by
  let v := Proj w
  have hp : ‖v‖ = ‖w‖ := by
    change ‖v.val‖ = ‖w.val‖
    rw [literalCoefficientState_val W pNeck w]
  have h := unaryCompletedSourceNormBounds hw.1.le d Planes v
  change Real.exp (-(2 * δ)) * ‖v‖ ≤ ‖(ordinaryOriginalCompletedSource C b R hR d) w‖ ∧
    ‖(ordinaryOriginalCompletedSource C b R hR d) w‖ ≤ ‖v‖ at h
  rwa [hp] at h


end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCompletedSource_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCompletedSource_norms
