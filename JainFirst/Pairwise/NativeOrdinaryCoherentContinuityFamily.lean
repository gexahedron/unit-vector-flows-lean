module

public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
public import JainFirst.Native.StripShiftQuotientTopology

/-!
# Full native continuity on the same ordinary correction family's ray

Restrict the original retained source gauges to a later neck ray.  Continuity
of the same correction in these coordinates, even only locally near each
neck, implies continuity of its literal compactified map and native strip.
The final all-stage consumer uses `StageCorrectionFamily.toPair`, so the
complete carrier and the empty stage have precisely the same treatment.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentContinuity

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Recovery (PairCorrectionFamily StageCorrectionFamily)
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open NativeOrdinaryTwistedSpliceSource TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (hW : NeckContinuousFrames W)
  (C : PairCorrectionFamily W)

/-- Pull back the original gauge neighborhood to a later ray of the same family. -/
def pairSourceNeighborhood {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) : Set (Ici N) :=
  neckRayInclusion G φ W (C.frames_start_le.trans hN) ⁻¹'
    (retainedTwistedSourceGauge G φ W hW
      (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)).neighborhood

theorem isOpen_pairSourceNeighborhood {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) :
    IsOpen (pairSourceNeighborhood φ W hW C hN a) :=
  (retainedTwistedSourceGauge G φ W hW
    (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)).isOpen_neighborhood.preimage
    (continuous_neckRayInclusion G φ W (C.frames_start_le.trans hN))

theorem mem_pairSourceNeighborhood {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) :
    a ∈ pairSourceNeighborhood φ W hW C hN a :=
  (retainedTwistedSourceGauge G φ W hW
    (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)).base_mem

/-- The literal original source parameter, with no new gauge choice. -/
def pairSourceParameter {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) :
    pairSourceNeighborhood φ W hW C hN a →
      (retainedTwistedSourceGauge G φ W hW
        (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)).neighborhood :=
  fun r ↦ ⟨neckRayInclusion G φ W (C.frames_start_le.trans hN) r.val, r.property⟩

theorem continuous_pairSourceParameter {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) :
    Continuous (pairSourceParameter φ W hW C hN a) :=
  ((continuous_neckRayInclusion G φ W (C.frames_start_le.trans hN)).comp
    continuous_subtype_val).subtype_mk _

/-- The exact zero in the fixed twisted source at the base neck. -/
def pairSourceCoordinates {N : ℝ} (hN : C.threshold ≤ N) (a : Ici N) :
    pairSourceNeighborhood φ W hW C hN a →
      StripW1p δ (twistedPlanes W
        (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)) 4 :=
  fun r ↦ readCorrection W
    (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)
    (retainedTwistedSourceGauge G φ W hW
      (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)) C
    (pairSourceParameter φ W hW C hN a r) (hN.trans r.val.property)

/-- A precise local source-coordinate condition, requiring only continuity
on some neighborhood of each neck in its original gauge domain. -/
def LocallyContinuousPairCoordinates {N : ℝ} (hN : C.threshold ≤ N) : Prop :=
  ∀ a : Ici N, ∃ U : Set (Ici N), ∃ hU : U ⊆ pairSourceNeighborhood φ W hW C hN a,
    IsOpen U ∧ a ∈ U ∧ Continuous (fun r : U ↦
      pairSourceCoordinates φ W hW C hN a ⟨r.val, hU r.property⟩)

/-- Continuity on each original gauge neighborhood supplies the local
condition by restriction to that very neighborhood. -/
theorem locallyContinuousPairCoordinates_of_continuous
    {N : ℝ} (hN : C.threshold ≤ N)
    (hCoordinates : ∀ a : Ici N, Continuous (pairSourceCoordinates φ W hW C hN a)) :
    LocallyContinuousPairCoordinates φ W hW C hN := by
  intro a
  exact ⟨pairSourceNeighborhood φ W hW C hN a, subset_rfl,
    isOpen_pairSourceNeighborhood φ W hW C hN a,
    mem_pairSourceNeighborhood φ W hW C hN a, hCoordinates a⟩

/-- Local fixed-source continuity gives full-square physical-map continuity
on the entire closed later ray, including its initial neck. -/
theorem continuous_pairNativeStrip_map_on_ray
    {N : ℝ} (hN : C.threshold ≤ N)
    (hCoordinates : LocallyContinuousPairCoordinates φ W hW C hN) :
    Continuous (fun r : Ici N ↦ (C.nativeStrip r.val (hN.trans r.property)).map) := by
  apply continuous_iff_continuousAt.2
  intro a
  obtain ⟨U, hU, hOpen, ha, hLocalCoordinates⟩ := hCoordinates a
  let includeU : U → pairSourceNeighborhood φ W hW C hN a :=
    fun r ↦ ⟨r.val, hU r.property⟩
  have hInclude : Continuous includeU := continuous_subtype_val.subtype_mk _
  let parameter : U → (retainedTwistedSourceGauge G φ W hW
      (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)).neighborhood :=
    pairSourceParameter φ W hW C hN a ∘ includeU
  have hParameter : Continuous parameter :=
    (continuous_pairSourceParameter φ W hW C hN a).comp hInclude
  have hLocal : Continuous (fun r : U ↦ (C.nativeStrip r.val.val (hN.trans r.val.property)).map) :=
    continuous_pairNativeStrip_map_of_fixedSource φ W
      (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)
      (retainedTwistedSourceGauge G φ W hW
        (neckRayInclusion G φ W (C.frames_start_le.trans hN) a)) hW C
      parameter hParameter (fun r ↦ hN.trans r.val.property) hLocalCoordinates
  have hOn : ContinuousOn (fun r : Ici N ↦ (C.nativeStrip r.val (hN.trans r.property)).map) U :=
    continuousOn_iff_continuous_domRestrict.2 hLocal
  exact hOn.continuousAt (hOpen.mem_nhds ha)

/-- Native strip continuity uses the topology induced by its same entire map. -/
theorem continuous_pairNativeStrip_on_ray
    {N : ℝ} (hN : C.threshold ≤ N)
    (hCoordinates : LocallyContinuousPairCoordinates φ W hW C hN) :
    Continuous (fun r : Ici N ↦ C.nativeStrip r.val (hN.trans r.property)) := by
  apply continuous_induced_rng.2
  exact continuous_pairNativeStrip_map_on_ray φ W hW C hN hCoordinates

/-- The quotient image of these same nonstationary recoveries is continuous. -/
theorem continuous_pairQuotient_on_ray
    {N : ℝ} (hN : C.threshold ≤ N)
    (hCoordinates : LocallyContinuousPairCoordinates φ W hW C hN)
    (hNS : ∀ r : Ici N, (C.nativeStrip r.val (hN.trans r.property)).Nonstationary) :
    Continuous (fun r : Ici N ↦ stripPoint (P.data stage) input output
      ⟨C.nativeStrip r.val (hN.trans r.property), hNS r⟩) :=
  (isQuotientMap_stripPoint (P.data stage) input output).continuous.comp
    ((continuous_pairNativeStrip_on_ray φ W hW C hN hCoordinates).subtype_mk hNS)

section AllStages

variable (S : StageCorrectionFamily P hw)
  (b : AllStageBrokenConfigurations G φ P)

/-- Complete-carrier application, including the empty stage.  The family is
restricted only in its parameter, retaining exactly its original native map. -/
theorem continuous_stageNativeStrip_map_on_ray
    {N : ℝ} (hN : S.threshold ≤ N)
    (hCoordinates : LocallyContinuousPairCoordinates φ
      (retainedFrames G φ hw b.left.val b.right.val)
      (retainedFrames_neckContinuous G φ hw b.left.val b.right.val) (S.toPair b) hN) :
    Continuous (fun r : Ici N ↦ (S.nativeStrip b r.val (hN.trans r.property)).map) :=
  continuous_pairNativeStrip_map_on_ray φ _
    (retainedFrames_neckContinuous G φ hw b.left.val b.right.val) (S.toPair b) hN hCoordinates

/-- The open-ray map used by native local fullness is the restriction of the
same closed-ray map; no point, zero, or source gauge is selected again. -/
theorem continuous_stageNativeStrip_map_on_open_ray
    {N : ℝ} (hN : S.threshold ≤ N)
    (hCoordinates : LocallyContinuousPairCoordinates φ
      (retainedFrames G φ hw b.left.val b.right.val)
      (retainedFrames_neckContinuous G φ hw b.left.val b.right.val) (S.toPair b) hN) :
    Continuous (fun r : Ioi N ↦ (S.nativeStrip b r.val (hN.trans r.property.le)).map) :=
  (continuous_stageNativeStrip_map_on_ray φ S b hN hCoordinates).comp
    (show Continuous (fun r : Ioi N ↦ (⟨r.val, r.property.le⟩ : Ici N)) from
      continuous_subtype_val.subtype_mk _)

end AllStages

end JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
