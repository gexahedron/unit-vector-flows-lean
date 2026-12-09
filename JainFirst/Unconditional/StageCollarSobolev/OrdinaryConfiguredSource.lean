module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryCompletedSourceEquiv
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryRawState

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

theorem ordinaryOriginalCompletedSource_readback :
    let data := originalUnarySobolevData d δ
    let e := ordinaryOriginalCompletedSource C b R hR d
    let η := ((C₀).tube.fullBoundedValue b₀ : ℝ × ℝ → Fibre) ∘ unaryStripCoordinate d
    ((e (C.family.correction b R hR)).val : ℂ → Jets) =ᵐ[data.measure]
      weightedJet data d η := by
  have hj := ordinaryOriginalCoefficientRawJet C b R hR
  exact unaryCompletedState_eq_weightedJet hw.1.le d Planes b₀
    ((C₀).tube.fullBoundedValue b₀ : ℝ × ℝ → Fibre) hj.1 hj.2

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCompletedSource_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCompletedSource_readback
