module

public import JainFirst.Unconditional.StageCoherentCorrections.General

/-!
# Audit of the general-family attachment of the coherent correction family

Every public theorem of `StageCoherentCorrections/General.lean` depends only on the three standard axioms (enforced by
`#guard_msgs`). The `example`s state the attachments in the shapes the consumers take: the projection is the family
itself, `hStart : S.start ≤ C.threshold`, `hRange : (C.inverse b R hR).range ≤ A.slice b ⟨R, hStart.trans hR⟩`, and
continuity of the unchanged zeros read through the original-ray gauges (both forms).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections.GeneralAudit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
  JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.StageGluing.Recovery (StageCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}
  (K : StageCoherentCorrectionFamily S C)

/-- The projection is literally the family's general correction family, over the original `S` and `C`. -/
example : K.toGeneral = K.family ∧ K.sourceThreshold = S ∧ K.phaseSlices = C :=
  ⟨K.toGeneral_eq, K.sourceThreshold_eq, K.phaseSlices_eq⟩

/-- `hStart` and `hRange` of the injectivity consumers, for the projected family over `S` and `C`. -/
example : ∃ hStart : S.start ≤ K.toGeneral.threshold,
    ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R),
      (K.toGeneral.inverse b R hR).range ≤ C.slice b ⟨R, hStart.trans hR⟩ :=
  ⟨K.start_le_toGeneral_threshold, K.range_inverse_le_slice⟩

/-- The slices' neck and the zero's slice membership. -/
example (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    C.neck ≤ K.toGeneral.threshold ∧
      K.toGeneral.correction b R hR ∈ C.slice b ⟨R, K.start_le_toGeneral_threshold.trans hR⟩ :=
  ⟨K.slice_neck_le_toGeneral_threshold, K.correction_mem_slice_toGeneral b R hR⟩

/-- The pair restriction keeps the same threshold, inverses and zeros. -/
example (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : (K.toGeneral.toPair b).threshold ≤ R) :
    (K.toGeneral.toPair b).threshold = K.family.threshold ∧
      (K.toGeneral.toPair b).inverse R hR = K.family.inverse b R hR ∧
      (K.toGeneral.toPair b).correction R hR = K.family.correction b R hR :=
  ⟨K.toGeneral_toPair_threshold b, K.toGeneral_toPair_inverse b R hR, K.toGeneral_toPair_correction b R hR⟩

/-- Continuity of the unchanged zeros through the original-ray gauge at every original-ray base neck `a ≥ N`. -/
example (b : AllStageBrokenConfigurations G φ P) (a : NeckRay (allStageRetainedFrames G φ hw b))
    (ha : K.family.threshold ≤ a.val) :
    Continuous (fun R : {R : (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
        (allStageRetainedFrames_neckContinuous G φ hw b) a).neighborhood //
          K.family.threshold ≤ R.val.val} ↦
      (intoLiteral (allStageRetainedFrames G φ hw b) a
        (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
          (allStageRetainedFrames_neckContinuous G φ hw b) a) R.1).symm
        (K.family.correction b R.1.val.val R.2)) :=
  K.continuous_correction_originalGauge b a ha

/-- The later-ray `readCorrection` form, for every later ray `Ici N` and every base neck on it. -/
example (b : AllStageBrokenConfigurations G φ P) {N : ℝ} (hN : (K.toGeneral.toPair b).threshold ≤ N) :
    ∀ a : Ici N, Continuous (fun r : ↥(neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
          ((K.toGeneral.toPair b).frames_start_le.trans hN) ⁻¹'
        (retainedTwistedSourceGauge G φ (retainedFrames G φ hw b.left.val b.right.val)
          (retainedFrames_neckContinuous G φ hw b.left.val b.right.val)
          (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
            ((K.toGeneral.toPair b).frames_start_le.trans hN) a)).neighborhood) ↦
      readCorrection (retainedFrames G φ hw b.left.val b.right.val)
        (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
          ((K.toGeneral.toPair b).frames_start_le.trans hN) a)
        (retainedTwistedSourceGauge G φ (retainedFrames G φ hw b.left.val b.right.val)
          (retainedFrames_neckContinuous G φ hw b.left.val b.right.val)
          (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
            ((K.toGeneral.toPair b).frames_start_le.trans hN) a))
        (K.toGeneral.toPair b)
        ⟨neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
          ((K.toGeneral.toPair b).frames_start_le.trans hN) r.val, r.property⟩
        (hN.trans r.val.property)) :=
  fun a ↦ K.continuous_pairSourceCoordinates b hN a

end JainFirst.Unconditional.StageCoherentCorrections.GeneralAudit

/-! ## Axioms of every public theorem of `General.lean` -/

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_eq

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_threshold

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_correction

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_threshold

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.toGeneral_toPair_correction

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.sourceThreshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.sourceThreshold_eq

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.phaseSlices_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.phaseSlices_eq

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.start_le_toGeneral_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.start_le_toGeneral_threshold

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.slice_neck_le_toGeneral_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.slice_neck_le_toGeneral_threshold

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.range_inverse_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.range_inverse_toGeneral

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.range_inverse_le_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.range_inverse_le_slice

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_slice_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_slice_toGeneral

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_correction_originalGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_correction_originalGauge

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_pairSourceCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_pairSourceCoordinates
