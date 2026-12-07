module

public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily
public import JainFirst.Unconditional.StageCoherentCorrections.General

/-!
# Native continuity of the actual coherent ordinary-stage family

Apply the full compactified-map continuity theorem to the published
`StageCoherentCorrectionFamily`.  Its `toGeneral` is the literal underlying
family, and `continuous_pairSourceCoordinates` reads its unchanged zeros
through the exact original retained twisted source gauge.  No correction,
frame, gauge, weight, or recovery map is selected here.

Every member of the complete original carrier, including the empty stage,
has continuous physical maps at the original threshold and on every later
closed or open neck ray.  The open-ray statement has the literal map used
by the native local-fullness consumer.
-/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ENNReal

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw}
  {A : AllStagePhysicalPhaseSlices G φ hw S}

namespace StageCoherentCorrectionFamily

variable (K : StageCoherentCorrectionFamily S A)
  (b : AllStageBrokenConfigurations G φ P)

/-- The literal full compactified maps of the actual coherent family are
continuous on every closed later ray, including that ray's initial neck. -/
theorem continuous_nativeStrip_map_on_ray
    {N : ℝ} (hN : K.toGeneral.threshold ≤ N) :
    Continuous (fun r : Ici N ↦
      (K.toGeneral.nativeStrip b r.val (hN.trans r.property)).map) := by
  refine NativeOrdinaryCoherentContinuity.continuous_stageNativeStrip_map_on_ray
    φ K.toGeneral b hN ?_
  refine NativeOrdinaryCoherentContinuity.locallyContinuousPairCoordinates_of_continuous
    φ (retainedFrames G φ hw b.left.val b.right.val)
    (retainedFrames_neckContinuous G φ hw b.left.val b.right.val)
    (K.toGeneral.toPair b) hN ?_
  intro a
  exact K.continuous_pairSourceCoordinates b hN a

/-- The same maps restricted to an open later ray, in exactly the form
required by native local fullness. -/
theorem continuous_nativeStrip_map_on_open_ray
    {N : ℝ} (hN : K.toGeneral.threshold ≤ N) :
    Continuous (fun r : Ioi N ↦
      (K.toGeneral.nativeStrip b r.val (hN.trans r.property.le)).map) :=
  (K.continuous_nativeStrip_map_on_ray b hN).comp
    (show Continuous (fun r : Ioi N ↦ (⟨r.val, r.property.le⟩ : Ici N)) from
      continuous_subtype_val.subtype_mk _)

/-- Continuity already holds on the original closed ray of the coherent
family; it requires no increase of its threshold. -/
theorem continuous_nativeStrip_map :
    Continuous (fun r : Ici K.toGeneral.threshold ↦
      (K.toGeneral.nativeStrip b r.val r.property).map) :=
  K.continuous_nativeStrip_map_on_ray b (le_refl _)

end StageCoherentCorrectionFamily

end JainFirst.Unconditional.StageCoherentCorrections
