module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryRetainedState
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryDisplacedReadback
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.V4 NativeInterface.V2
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
  (R : ℝ) (hR : C.family.threshold ≤ R)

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

/-- The selected original ordinary coefficient state is represented by its
actual smooth physical displacement, including both raw real derivatives. -/
theorem ordinaryOriginalCoefficientRawJet :
    let ξ := ((C₀).tube.fullBoundedValue b₀ : ℝ × ℝ → Fibre)
    ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
      ((b₀).val : ℝ × ℝ → Jets) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ := by
  have hState := ordinaryRetainedCoefficientState_readback C b R hR
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (sphereProductModel (Dart E)) ∞
      (stripMap ((C₀).tube.map b₀)) Floer.closedStrip := by
    rw [← hState.2]
    exact (C.family.nativeStrip b R hR).smooth
  have hξ := ordinary_actual_displaced_smooth G φ _ _ _ (C₀) hState.1 hs
  exact ⟨hξ, (C₀).tube.fullBoundedValue_rawJet_of_contDiffOn hw.1.le b₀ hξ⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCoefficientRawJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCoefficientRawJet
