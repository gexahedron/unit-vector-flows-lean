module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesComponentFrames
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesTest
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesCharts

/-! Normalize each fixed phase against its actual component translation,
using that component's physical compatible-core frame and the same fixed
isometry that identifies the full normalized plateau tube. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane

/-- The nonzero translation is measured in the exact original compatible
core chart, not in an independently selected Floer model. -/
theorem exists_originalComponentTranslationField_ne_zero
    {i o : mixedStageChord G (P.data s) s} (w : Strip (P.data s) i o)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened W.axes))
    (hn : w.Nonstationary) :
    ∃ z ∈ Floer.openStrip, mixedStageCompatibleCoreTranslationField G φ W.axes w T z ≠ 0 := by
  obtain ⟨S,_,hTube,_,_,_,_⟩ := exists_mixedStageCompatibleCore_spatialStripTube G φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G w) T δ hw.1.le 1 zero_lt_one
  obtain ⟨z,hz,hne⟩ := exists_component_longitudinal_ne_zero G w hn
  refine ⟨z,hz,?_⟩
  rw [mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ W.axes w T S hTube hz]
  exact fun h ↦ hne ((S.frame 0 z).injective (h.trans (map_zero _).symm))

/-- The field whose compact test reads the fixed normalized left tube. -/
def leftPhysicalTranslation (w : Point) : Fibre :=
  (leftComponentCoordinate W).symm
    (mixedStageCompatibleCoreTranslationField G φ W.axes u W.left w)

/-- The right field uses the same fixed physical output-to-middle bridge
as the entire right plateau tube, including the original component's
actual frame choice. -/
def rightPhysicalTranslation (w : Point) : Fibre :=
  (rightComponentCoordinate W).symm
    (mixedStageCompatibleCoreTranslationField G φ W.axes v W.right w)

/-- Both normalized physical covectors are selected before every later
neck length, on one bounded open component window. -/
theorem exists_originalPairPhaseTests (hu : u.Nonstationary) (hv : v.Nonstationary) :
    ∃ B > (0 : ℝ), ∃ (KL KR : InteriorPhaseTest Fibre),
      tsupport KL.cutoff ⊆ componentPhaseWindow B ∧
      tsupport KR.cutoff ⊆ componentPhaseWindow B ∧
      (∫ w,KL.cutoff w * KL.covector (leftPhysicalTranslation W w)) = 1 ∧
      (∫ w,KR.cutoff w * KR.covector (rightPhysicalTranslation W w)) = 1 := by
  obtain ⟨zL,hzL,hnL⟩ := exists_originalComponentTranslationField_ne_zero W u W.left hu
  obtain ⟨zR,hzR,hnR⟩ := exists_originalComponentTranslationField_ne_zero W v W.right hv
  let B := max |zL.1| |zR.1| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : zL ∈ componentPhaseWindow B := by
    refine ⟨?_,hzL⟩
    constructor <;> dsimp [B] <;> linarith [le_abs_self zL.1,neg_le_abs zL.1,le_max_left |zL.1| |zR.1|]
  have hR : zR ∈ componentPhaseWindow B := by
    refine ⟨?_,hzR⟩
    constructor <;> dsimp [B] <;> linarith [le_abs_self zR.1,neg_le_abs zR.1,le_max_right |zL.1| |zR.1|]
  have hsL : ContDiffOn ℝ ∞ (leftPhysicalTranslation W) (componentPhaseWindow B) :=
    (leftComponentCoordinate W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((contDiffOn_mixedStageCompatibleCoreTranslationField G φ W.axes u W.left).mono
        (fun _ hw ↦ Ioo_subset_Icc_self hw.2))
  have hsR : ContDiffOn ℝ ∞ (rightPhysicalTranslation W) (componentPhaseWindow B) :=
    (rightComponentCoordinate W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((contDiffOn_mixedStageCompatibleCoreTranslationField G φ W.axes v W.right).mono
        (fun _ hw ↦ Ioo_subset_Icc_self hw.2))
  have hneL : leftPhysicalTranslation W zL ≠ 0 := by
    intro h
    apply hnL
    exact (leftComponentCoordinate W).symm.injective (h.trans (map_zero _).symm)
  have hneR : rightPhysicalTranslation W zR ≠ 0 := by
    intro h
    apply hnR
    exact (rightComponentCoordinate W).symm.injective (h.trans (map_zero _).symm)
  obtain ⟨KL,hKLS,_,hKL⟩ := exists_normalized_componentPhaseTest
    (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hsL hL hneL
  obtain ⟨KR,hKRS,_,hKR⟩ := exists_normalized_componentPhaseTest
    (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hsR hR hneR
  exact ⟨B,hB,KL,KR,hKLS,hKRS,hKL,hKR⟩

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_originalPairPhaseTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_originalPairPhaseTests
