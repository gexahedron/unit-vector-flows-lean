module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessUniformBridge
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverseRetained
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessUniformBridge

/-! Exact ordinary slice coverage for the paper's retained selection.
On the empty stage, above-weight end jets come from the same accepted
local packet. At a nonempty stage StageWeight already supplies them. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity Unconditional.Gluing
open NativeBaseStage NativeOrdinaryPhysicalPhaseSlices NativeOrdinarySliceClosenessMiddleInverse

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
  {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m}
  {W : RetainedFrames G φ hw u v}

private theorem retained_central_original_readback :
    RetainedOrdinaryCentralReadback W :=
  exists_retained_middle_readback W

/-- All sufficiently late representatives are in the exact original weighted
source at the unchanged packet weight, with both original phases zero. -/
theorem original_packet_ordinary_sliceCloseness
    (C : OriginalPairPhysicalPhaseSlices W) {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (N : ℝ) (hN : W.frames.start ≤ N) :
    let ray (r : ℝ) : NeckRay W := ⟨max r N, hN.trans (le_max_right r N)⟩
    SliceCloseness (P.data s)
      (fun r ↦ (W.restored (ray r).val (ray r).property).coefficientSection.tube)
      (fun r ↦ (W.restored (ray r).val (ray r).property).coefficientSection.equation
        (W.restored (ray r).val (ray r).property).offset)
      (fun r ↦ C.coefficientPhasePair (ray r)) u v :=
  ordinary_sliceCloseness_of_uniform_readback C
    (uniform_readback_of_central_on_original_packet W retained_central_original_readback hPacket) N hN

/-- A nonempty stage needs no separate empty-stage acceptance input. -/
theorem nonempty_stage_ordinary_sliceCloseness
    (C : OriginalPairPhysicalPhaseSlices W) (hs : s ≠ ∅)
    (N : ℝ) (hN : W.frames.start ≤ N) :
    let ray (r : ℝ) : NeckRay W := ⟨max r N, hN.trans (le_max_right r N)⟩
    SliceCloseness (P.data s)
      (fun r ↦ (W.restored (ray r).val (ray r).property).coefficientSection.tube)
      (fun r ↦ (W.restored (ray r).val (ray r).property).coefficientSection.equation
        (W.restored (ray r).val (ray r).property).offset)
      (fun r ↦ C.coefficientPhasePair (ray r)) u v := by
  obtain ⟨γ,hγ,hW,hL,hR⟩ := exists_same_ordinary_three_end_rates_of_nonempty hw hs i m o
  exact ordinary_sliceCloseness_of_uniform_readback C
    (uniform_readback_of_central_and_retained_ends W retained_central_original_readback hγ hW hL hR) N hN

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.original_packet_ordinary_sliceCloseness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.original_packet_ordinary_sliceCloseness

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.nonempty_stage_ordinary_sliceCloseness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.nonempty_stage_ordinary_sliceCloseness
