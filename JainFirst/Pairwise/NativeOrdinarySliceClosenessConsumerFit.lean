module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessAssembly
public import JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessPhaseFit
import all JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
import all JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
import all JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Unconditional.StageGluing.Recovery.General

/-! The retained ordinary readback feeds the actual coherent-family cover.
The two original phase kernels give exactly the range of its original
inverse after the coefficient-source transport. No alternate representative,
section, tube, weight, or coherent correction family is chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity Unconditional.Gluing
open NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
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
  {N : ℝ} (hN : K.family.threshold ≤ N)

local notation "W" => retainedFrames G φ hw b.left.val b.right.val
local notation "D" => P.data b.stage

/-- The two original scalar phase tests in the same coefficient source
and on the same total retained ray as the published uniqueness theorem. -/
def stagePhasePair (r : ℝ) :
    StripW1p δ (stagePlanes K b hN r) 4 →L[ℝ] (Fin 2 → ℝ) :=
  (C.member b).coefficientPhasePair
    (⟨max r N,(K.family.frames_start_le b).trans (stage_neck_le_max K hN r)⟩ : NeckRay W)

/-- The phase-zero condition is precisely membership in the range of the
coherent family's **own** right inverse, on every value of the total ray. -/
theorem stagePhasePair_ker (r : ℝ) :
    (stagePhasePair K b hN r).ker = (stageQ K b hN r).range := by
  let R : NeckRay W := ⟨max r N,(K.family.frames_start_le b).trans (stage_neck_le_max K hN r)⟩
  let e := literalCoefficientState W R
  ext x
  have hSlice : (K.family.inverse b (max r N) (stage_neck_le_max K hN r)).range =
      (C.member b).slice R :=
    K.inverse_range b (max r N) (stage_neck_le_max K hN r)
  constructor
  · intro hx
    have hz : stagePhasePair K b hN r x = 0 := hx
    have hy : e.symm x ∈ (C.member b).slice R :=
      ⟨congrFun hz (0 : Fin 2),congrFun hz (1 : Fin 2)⟩
    rw [← hSlice] at hy
    obtain ⟨z,hz'⟩ := hy
    refine ⟨z,?_⟩
    change e (K.family.inverse b (max r N) (stage_neck_le_max K hN r) z) = x
    exact (congrArg (fun p ↦ e p) hz').trans (e.apply_symm_apply x)
  · rintro ⟨z,hz⟩
    change e (K.family.inverse b (max r N) (stage_neck_le_max K hN r) z) = x at hz
    have hy : K.family.inverse b (max r N) (stage_neck_le_max K hN r) z ∈
        (C.member b).slice R := hSlice.le ⟨z,rfl⟩
    have hxy : e.symm x = K.family.inverse b (max r N) (stage_neck_le_max K hN r) z :=
      (congrArg (fun p ↦ e.symm p) hz.symm).trans (e.symm_apply_apply _)
    change stagePhasePair K b hN r x = 0
    funext j
    fin_cases j
    · change (C.member b).left_functional R (e.symm x) = 0
      rw [hxy]
      exact hy.1
    · change (C.member b).right_functional R (e.symm x) = 0
      rw [hxy]
      exact hy.2

/-- Slice closeness for the exact total families used by the coherent
correction's published value-uniqueness consumer. -/
theorem stage_sliceCloseness_of_uniform_readback
    (hRead : RetainedOrdinaryUniformReadback W) :
    SliceCloseness D (stageTube K b hN) (stageSec K b hN)
      (stagePhasePair K b hN) b.left.val b.right.val :=
  ordinary_sliceCloseness_of_uniform_readback (C.member b) hRead N
    ((K.family.frames_start_le b).trans hN)

/-- The retained coherent correction covers every strip sequence
converging to this broken pair at strip level. This is the exact
conclusion of the already published `stage_stripCover` consumer. -/
theorem exists_stage_stripCover_of_uniform_readback
    (hRead : RetainedOrdinaryUniformReadback W) :
    ∃ N : ℝ, ∃ hN : K.family.threshold ≤ N,
      ∀ w : ℕ → Strip D b.input b.output,
        StripBrokenConverges D w b.left.val b.right.val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ a : ℝ, ∀ z ∈ Floer.closedStrip,
          stripMap ((stageTube K b hN R).map (stageSol K b hN R)) z =
            stripMap (w m).map (z + (a,0)) := by
  obtain ⟨ν,hν,N,hN,hCover⟩ := stage_stripCover K b
  refine ⟨N,hN,hCover b.left.val b.right.val (stagePhasePair K b hN) ?_
    (stage_sliceCloseness_of_uniform_readback K b hN hRead)⟩
  intro r _ x hx
  rw [← stagePhasePair_ker K b hN r]
  exact hx

/-- The published total tube solution is literally the recovered native
strip of the same family, with no change of gauge or weighted state. -/
theorem stageSol_map_eq_nativeStrip (r : ℝ) :
    (stageTube K b hN r).map (stageSol K b hN r) =
      (K.family.nativeStrip b (max r N) (stage_neck_le_max K hN r)).map := by
  rw [K.family.nativeStrip_map]
  exact OriginalPairPhysicalPhaseSlices.coefficientState_map
    (⟨max r N,(K.family.frames_start_le b).trans (stage_neck_le_max K hN r)⟩ : NeckRay W)
    (K.family.correction b (max r N) (stage_neck_le_max K hN r))

/-- The strip cover written directly in the actual native recovery
family. Beyond the post-uniqueness threshold the neck is `R`, not a
substitute evaluation at a different neck. -/
theorem exists_stage_nativeStripCover_of_uniform_readback
    (hRead : RetainedOrdinaryUniformReadback W) :
    ∃ N : ℝ, ∃ hN : K.family.threshold ≤ N,
      ∀ w : ℕ → Strip D b.input b.output,
        StripBrokenConverges D w b.left.val b.right.val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ (R : ℝ) (hR : N < R), R₁ < R ∧
          ∃ a : ℝ, ∀ z ∈ Floer.closedStrip,
            stripMap (K.family.nativeStrip b R (hN.trans hR.le)).map z =
              stripMap (w m).map (z + (a,0)) := by
  obtain ⟨N,hN,hCover⟩ := exists_stage_stripCover_of_uniform_readback K b hRead
  refine ⟨N,hN,fun w hBroken R₁ ↦ ?_⟩
  filter_upwards [hCover w hBroken R₁] with m hm
  obtain ⟨R,hR,hR₁,a,hMap⟩ := hm
  refine ⟨R,hR,hR₁,a,?_⟩
  have hNative (r : ℝ) (hr : K.family.threshold ≤ r) (he : r = R) :
      (K.family.nativeStrip b r hr).map = (K.family.nativeStrip b R (hN.trans hR.le)).map := by
    subst r
    rfl
  rw [stageSol_map_eq_nativeStrip K b hN R, hNative _ _ (max_eq_left hR.le)] at hMap
  exact hMap

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.stagePhasePair_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.stagePhasePair_ker

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.stage_sliceCloseness_of_uniform_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.stage_sliceCloseness_of_uniform_readback

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_stripCover_of_uniform_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_stripCover_of_uniform_readback

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.stageSol_map_eq_nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.stageSol_map_eq_nativeStrip

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_nativeStripCover_of_uniform_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_stage_nativeStripCover_of_uniform_readback
