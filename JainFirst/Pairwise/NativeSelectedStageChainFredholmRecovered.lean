module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeRestoredStageClass
public import JainFirst.Unconditional.StageGluing.Correction.Main
import all JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual recovered retained strips have the summed original index

The genuine two-component chain formula and the proved polygon-class addition
identify the index of every sufficiently long-neck regional retained zero.
The actual correction already chosen by the original pairwise Newton theorem
therefore has index two when the two original components have index one.
The same family, weight, frames, correction function, region and full chord
paths remain in use. No class-addition or correction provider is a premise
of the final actual-choice theorem; no global collar is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 NativeInterface.V2 NativeSelectedStageChain NativeRestoredStage
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Correction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveredIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
  {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

private theorem index_add_of_polygonClass_add
    (source : Strip (P.data stage) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    (selectedSection G φ P hw hs source).linearization.index =
      (selectedSection G φ P hw hs u).linearization.index +
        (selectedSection G φ P hw hs v).linearization.index := by
  let inputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
    Fin.cases middle (fun _ ↦ input)
  let outputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
    Fin.cases output (fun _ ↦ middle)
  let pieces : ∀ i : Fin (1 + 1), Strip (P.data stage) (inputs i) (outputs i) :=
    Fin.cases u (fun _ ↦ v)
  have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
    intro i
    fin_cases i
    rfl
  have hZero : stageClosedDifference G source inputs outputs pieces rfl hMatch rfl = 0 := by
    apply Subtype.ext
    change mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (pieces i).polygonClass) = 0
    rw [Fin.sum_univ_two]
    change mixedStagePairClassMap G stage (source.polygonClass - (u.polygonClass + v.polygonClass)) = 0
    rw [hClass, sub_self, map_zero]
  have hIndex := selectedSection_index_sub_sum_eq_maslov
    G φ P hw hs source inputs outputs pieces rfl hMatch rfl
  rw [hZero, map_zero, Fin.sum_univ_two] at hIndex
  change (selectedSection G φ P hw hs source).linearization.index -
    ((selectedSection G φ P hw hs u).linearization.index +
      (selectedSection G φ P hw hs v).linearization.index) = 0 at hIndex
  exact sub_eq_zero.mp hIndex

/-- Every actual regional zero of the original retained family has the
sum of the original component indices at all sufficiently long necks.
The needed class addition is constructed for that very recovered strip. -/
theorem eventually_retainedFrames_nativeStrip_index_add
    (W : RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (selectedSection G φ P hw hs
        (retainedFrames_nativeStrip G φ W R hR b hb hz)).linearization.index =
          (selectedSection G φ P hw hs u).linearization.index +
            (selectedSection G φ P hw hs v).linearization.index := by
  filter_upwards [eventually_retainedFrames_nativeStrip_class_add G φ P u v hs W]
    with R hClass hR b hb hz
  exact index_add_of_polygonClass_add G φ P hw hs u v
    (retainedFrames_nativeStrip G φ W R hR b hb hz) (hClass hR b hb hz)

/-- Two original index-one components give an actual recovered strip of
index two, for every original retained regional zero at a long neck. -/
theorem eventually_retainedFrames_nativeStrip_index_two
    (hU : (selectedSection G φ P hw hs u).linearization.index = 1)
    (hV : (selectedSection G φ P hw hs v).linearization.index = 1)
    (W : RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (selectedSection G φ P hw hs
        (retainedFrames_nativeStrip G φ W R hR b hb hz)).linearization.index = 2 := by
  filter_upwards [eventually_retainedFrames_nativeStrip_index_add G φ P hw hs u v W]
    with R hR hNeck b hb hz
  simpa only [hU, hV, one_add_one_eq_two] using hR hNeck b hb hz

/-- Read the native strip of the exact correction function in the original
retained pairwise Newton object, with its own region and zero proofs. -/
def retainedCorrection_nativeStrip (C : RetainedCorrection hw hs u v)
    (R : ℝ) (hR : C.start ≤ R) : Strip (P.data stage) input output :=
  retainedFrames_nativeStrip G φ (retainedFrames G φ hw u v) R (C.frames_start_le.trans hR)
    (C.correction R hR) (C.correction_mem_region R hR) (C.sectionMap_correction R hR)

/-- The already constructed original pairwise Newton correction has actual
retained index two. Its correction, inverse, radius and threshold are those
of `retainedCorrection`; neither a zero nor a correction family is supplied.
Uniformity is for this broken pair, with no global neck-selection claim. -/
theorem eventually_originalRetainedCorrection_index_two
    (hRegular : AllStripsRegular G φ P hw)
    (hU : (selectedSection G φ P hw hs u).linearization.index = 1)
    (hV : (selectedSection G φ P hw hs v).linearization.index = 1) :
    let C := retainedCorrection hw hRegular hs u v
    ∀ᶠ R : ℝ in atTop, ∀ (hR : C.start ≤ R),
      (selectedSection G φ P hw hs
        (retainedCorrection_nativeStrip G φ P hw hs u v C R hR)).linearization.index = 2 := by
  let C := retainedCorrection hw hRegular hs u v
  change ∀ᶠ R : ℝ in atTop, ∀ (hR : C.start ≤ R),
    (selectedSection G φ P hw hs
      (retainedCorrection_nativeStrip G φ P hw hs u v C R hR)).linearization.index = 2
  filter_upwards [eventually_retainedFrames_nativeStrip_index_two G φ P hw hs u v hU hV
    (retainedFrames G φ hw u v)] with R hIndex hR
  exact hIndex (C.frames_start_le.trans hR) (C.correction R hR)
    (C.correction_mem_region R hR) (C.sectionMap_correction R hR)

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
