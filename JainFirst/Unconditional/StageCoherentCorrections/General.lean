module

public import JainFirst.Unconditional.StageCoherentCorrections.Main

/-!
# The coherent family as a general family: the consumers' attachment

Adapter for the consumers of `strip-gluing--stage-coherent-corrections` (injectivity, native continuity). Nothing is
chosen here: every object is read off a given `K : StageCoherentCorrectionFamily S C`.

* `StageCoherentCorrectionFamily.toGeneral K : StageCorrectionFamily P hw` is literally `K.family` (rfl lemmas for its
  threshold, inverses, zeros and pair restrictions); `sourceThreshold K = S` and `phaseSlices K = C` are the original
  source threshold and phase family the family is stated over.
* `start_le_toGeneral_threshold : S.start ≤ K.toGeneral.threshold`, `slice_neck_le_toGeneral_threshold`,
  `range_inverse_le_slice : (K.toGeneral.inverse b R hR).range ≤ C.slice b ⟨R, _⟩` (the shape of the hypotheses
  `hStart`, `hRange` of the injectivity consumers) and the membership of the zero in the slice.
* `continuous_correction_originalGauge`: the continuity clause read through the ORIGINAL-ray gauge
  `retainedTwistedSourceGauge G φ (W b) (allStageRetainedFrames_neckContinuous G φ hw b) a` at any original-ray base
  neck `a ≥ N`: the same zeros `K.family.correction`, the same gauge (the common-ray gauge `S.weightedGauge b a'` is its
  restriction `restrictGaugeAlong`, so the two readings agree definitionally), derived from `continuous_carried`.
* `continuous_pairSourceCoordinates`: the same statement in the later-ray shape `readCorrection W (i a) (A a) C ⟨i r, _⟩`
  on the preimage `i ⁻¹' (A a).neighborhood ⊆ Ici N`, with `C = K.toGeneral.toPair b`,
  `W = retainedFrames G φ hw b.left.val b.right.val`, `hW = retainedFrames_neckContinuous …`, `i` the inclusion of
  `Ici N` in the original ray and `A a` the original-ray gauge at `i a`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageGluing.Recovery (StageCorrectionFamily PairCorrectionFamily)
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

local notation "B" => AllStageBrokenConfigurations G φ P

namespace StageCoherentCorrectionFamily

variable (K : StageCoherentCorrectionFamily S C)

/-! ## The general family and its original data -/

/-- **The literal projection to a general correction family**: the family itself. -/
def toGeneral : StageCorrectionFamily P hw := K.family

/-- The original source threshold (twists and gauges) the family is stated over. -/
abbrev sourceThreshold (_ : StageCoherentCorrectionFamily S C) : AllStageTwistedSourceThreshold G φ hw := S

/-- The original two-phase slices the family is stated over. -/
abbrev phaseSlices (_ : StageCoherentCorrectionFamily S C) : AllStagePhysicalPhaseSlices G φ hw S := C

theorem toGeneral_eq : K.toGeneral = K.family := rfl

theorem toGeneral_threshold : K.toGeneral.threshold = K.family.threshold := rfl

theorem toGeneral_inverse (b : B) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    K.toGeneral.inverse b R hR = K.family.inverse b R hR := rfl

theorem toGeneral_correction (b : B) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    K.toGeneral.correction b R hR = K.family.correction b R hR := rfl

theorem toGeneral_toPair_threshold (b : B) : (K.toGeneral.toPair b).threshold = K.family.threshold := rfl

theorem toGeneral_toPair_inverse (b : B) (R : ℝ) (hR : (K.toGeneral.toPair b).threshold ≤ R) :
    (K.toGeneral.toPair b).inverse R hR = K.family.inverse b R hR := rfl

theorem toGeneral_toPair_correction (b : B) (R : ℝ) (hR : (K.toGeneral.toPair b).threshold ≤ R) :
    (K.toGeneral.toPair b).correction R hR = K.family.correction b R hR := rfl

theorem sourceThreshold_eq : K.sourceThreshold = S := rfl

theorem phaseSlices_eq : K.phaseSlices = C := rfl

/-! ## Threshold and slice attachments -/

/-- The original source threshold is at most the threshold of the projected family. -/
theorem start_le_toGeneral_threshold : S.start ≤ K.toGeneral.threshold := K.source_start_le

/-- The slices' neck is at most the threshold of the projected family. -/
theorem slice_neck_le_toGeneral_threshold : C.neck ≤ K.toGeneral.threshold := K.slice_neck_le

/-- The range of every actual inverse is the original two-phase slice at the same neck. -/
theorem range_inverse_toGeneral (b : B) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    (K.toGeneral.inverse b R hR).range = C.slice b ⟨R, K.start_le_toGeneral_threshold.trans hR⟩ :=
  K.inverse_range b R hR

/-- **The range of every actual inverse lies in the original two-phase slice at the same neck.** -/
theorem range_inverse_le_slice (b : B) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    (K.toGeneral.inverse b R hR).range ≤ C.slice b ⟨R, K.start_le_toGeneral_threshold.trans hR⟩ :=
  (K.inverse_range b R hR).le

/-- The actual zero lies in the original two-phase slice at the same neck. -/
theorem correction_mem_slice_toGeneral (b : B) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    K.toGeneral.correction b R hR ∈ C.slice b ⟨R, K.start_le_toGeneral_threshold.trans hR⟩ :=
  K.correction_mem_slice b R hR

/-! ## Continuity through the original-ray gauges -/

/-- **The continuity clause in the original-ray gauge form.** For every member `b` and every base neck `a` of the
original ray of its retained framed family with `N ≤ a`, the unchanged zeros `K.family.correction b R _`, read in the
fixed twisted source at `a` through the original-ray gauge `retainedTwistedSourceGauge … a` followed by the twist at
`R`, are continuous on the gauge neighbourhood of `a` intersected with `R ≥ N`. -/
theorem continuous_correction_originalGauge (b : B) (a : NeckRay (allStageRetainedFrames G φ hw b))
    (ha : K.family.threshold ≤ a.val) :
    Continuous (fun R : {R : (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
        (allStageRetainedFrames_neckContinuous G φ hw b) a).neighborhood //
          K.family.threshold ≤ R.val.val} ↦
      ((((retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
          (allStageRetainedFrames_neckContinuous G φ hw b) a).gauge R.1).sourceEquiv δ hw.1.le 4).trans
        (literalSourceTwist (allStageRetainedFrames G φ hw b) R.1.val)).symm
        (K.family.correction b R.1.val.val R.2)) := by
  let a' : Ici S.start := ⟨a.val, K.source_start_le.trans ha⟩
  have hc := K.continuous_carried b a' ha
  let j : {R : (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
        (allStageRetainedFrames_neckContinuous G φ hw b) a).neighborhood //
          K.family.threshold ≤ R.val.val} →
      {R : (S.weightedGauge b a').neighborhood // K.family.threshold ≤ R.val.val} :=
    fun R ↦ ⟨⟨⟨R.1.val.val, K.source_start_le.trans R.2⟩, R.1.property⟩, R.2⟩
  have hj : Continuous j := by
    have h1 : Continuous (fun R : {R : (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
        (allStageRetainedFrames_neckContinuous G φ hw b) a).neighborhood //
          K.family.threshold ≤ R.val.val} ↦
        (⟨R.1.val.val, K.source_start_le.trans R.2⟩ : Ici S.start)) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact (h1.subtype_mk _).subtype_mk _
  refine (hc.comp hj).congr fun R ↦ ?_
  rfl

/-- The same continuity in the later-ray coordinates `readCorrection W (i a) (A a) C ⟨i r, _⟩` on the preimage
`i ⁻¹' (A a).neighborhood ⊆ Ici N`, for `C = K.toGeneral.toPair b`, the literal retained frames
`retainedFrames G φ hw b.left.val b.right.val` with `retainedFrames_neckContinuous`, the inclusion `i` of `Ici N` in
their ray and the original-ray gauge `A a` at `i a`. -/
theorem continuous_pairSourceCoordinates (b : B) {N : ℝ} (hN : (K.toGeneral.toPair b).threshold ≤ N)
    (a : Ici N) :
    Continuous (fun r : ↥(neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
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
        (hN.trans r.val.property)) := by
  have hc := K.continuous_correction_originalGauge b
    (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
      ((K.toGeneral.toPair b).frames_start_le.trans hN) a) (hN.trans a.property)
  let j : ↥(neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
          ((K.toGeneral.toPair b).frames_start_le.trans hN) ⁻¹'
        (retainedTwistedSourceGauge G φ (retainedFrames G φ hw b.left.val b.right.val)
          (retainedFrames_neckContinuous G φ hw b.left.val b.right.val)
          (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
            ((K.toGeneral.toPair b).frames_start_le.trans hN) a)).neighborhood) →
      {R : (retainedTwistedSourceGauge G φ (allStageRetainedFrames G φ hw b)
        (allStageRetainedFrames_neckContinuous G φ hw b)
        (neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
          ((K.toGeneral.toPair b).frames_start_le.trans hN) a)).neighborhood //
          K.family.threshold ≤ R.val.val} :=
    fun r ↦ ⟨⟨neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
      ((K.toGeneral.toPair b).frames_start_le.trans hN) r.val, r.property⟩, hN.trans r.val.property⟩
  have hj : Continuous j := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_neckRayInclusion G φ (retainedFrames G φ hw b.left.val b.right.val)
      ((K.toGeneral.toPair b).frames_start_le.trans hN)).comp continuous_subtype_val
  refine (hc.comp hj).congr fun r ↦ ?_
  rfl

end StageCoherentCorrectionFamily

end JainFirst.Unconditional.StageCoherentCorrections
