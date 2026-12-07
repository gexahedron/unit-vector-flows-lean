module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessAssembly
public import JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessPhaseFit
import all JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
import all JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
import all JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Unconditional.StageGluing.Recovery.General

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessConsumerFit
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessSelected
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessUniformBridge

/-! The selected original local packet now supplies the original
coherent collar's actual recovered native strips in ordinary coverage. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity Unconditional.Gluing
open NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open NativeOrdinarySliceClosenessMiddleInverse NativeBaseStage
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)
open Unconditional.CollarValueUniqueness.Consumer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}
  (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P)

local notation "W" => retainedFrames G φ hw b.left.val b.right.val
local notation "D" => P.data b.stage


/-- The selected packet really attaches slice closeness to the exact
ordinary consumer, including its original uniqueness threshold and the
native correction of the same selected coherent family. -/
theorem exists_stage_nativeStripCover_on_original_packet
    {rate : ℝ} (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    ∃ N : ℝ, ∃ hN : K.family.threshold ≤ N,
      ∀ w : ℕ → Strip D b.input b.output,
        StripBrokenConverges D w b.left.val b.right.val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ (R : ℝ) (hR : N < R), R₁ < R ∧
          ∃ a : ℝ, ∀ z ∈ Floer.closedStrip,
            stripMap (K.family.nativeStrip b R (hN.trans hR.le)).map z =
              stripMap (w m).map (z + (a,0)) := by
  apply exists_stage_nativeStripCover_of_uniform_readback K b
  apply uniform_readback_of_central_on_original_packet W _ hPacket
  exact exists_retained_middle_readback W

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_nativeStripCover_on_original_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_nativeStripCover_on_original_packet
