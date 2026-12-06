module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
public import JainFirst.Unconditional.StageGluing.Recovery.General
public import JainFirst.Floer.CompactStripShift

/-!
# Exact physical phase equations for the original ordinary corrections

The source slice and the physical phases belong to the same retained framed
family. Membership of the actual correction in that slice gives two exact
zero equations on its literal physical map. No zero, frame, inverse, radius,
weight or full end chord is replaced.

These are supplied-family implications. Their slice hypothesis is a field
promised by the separately constructed coherent family, not a consequence
claimed for the older independently selected pointwise corrections.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity

open Floer TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false

/-- The two original physical shift conventions have opposite signs. -/
theorem shiftedPhysicalMap_compactStripShift {M : Type*} [MetricSpace M]
    (a b : ℝ) (m : C(ChordInterval × ChordInterval, M)) :
    shiftedPhysicalMap a (compactStripShift b m) = shiftedPhysicalMap (a - b) m := by
  ext z
  change stripMap (compactStripShift b m) (z - (a, 0)) =
    stripMap m (z - (a - b, 0))
  rw [stripMap_compactStripShift]
  apply congrArg (stripMap m)
  apply Prod.ext
  · change z.1 - a + b = z.1 - (a - b)
    ring
  · simp

end JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open NativeOrdinaryPhysicalPhaseSlices TrineAmbient.PhysicalPhaseSlices
open NativeOrdinaryCoherentInjectivity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}

namespace PairCorrectionFamily

/-- The actual corrections lie in the two original physical phase kernels.
This assertion selects no new family and makes no injectivity assumption. -/
def HasPhysicalSlices (C : PairCorrectionFamily W) (S : OriginalPairPhysicalPhaseSlices W) : Prop :=
  ∀ (R : ℝ) (hR : C.threshold ≤ R),
    C.correction R hR ∈ S.slice ⟨R, C.frames_start_le.trans hR⟩

/-- The correction clause already places the actual zero in the retained
inverse range. A sliced inverse therefore gives the exact physical slice
membership, without a new condition on the chosen zero. -/
theorem hasPhysicalSlices_of_inverse_range (C : PairCorrectionFamily W)
    (S : OriginalPairPhysicalPhaseSlices W)
    (hRange : ∀ (R : ℝ) (hR : C.threshold ≤ R),
      (C.inverse R hR).range ≤ S.slice ⟨R, C.frames_start_le.trans hR⟩) :
    C.HasPhysicalSlices S := by
  intro R hR
  exact hRange R hR (C.isCorrection R hR).2.2.2.2.2.1

/-- Exact phase calibration of the literal native recovery at the two
component positions. The geometric phase threshold is retained explicitly. -/
theorem physicalPhase_equations (C : PairCorrectionFamily W)
    (S : OriginalPairPhysicalPhaseSlices W) (hSlice : C.HasPhysicalSlices S)
    (R : ℝ) (hR : C.threshold ≤ R) (hS : S.neck ≤ R) :
    (shiftedPhysicalMap R (C.nativeStrip R hR).map ∈ S.left_domain ∧
      S.left_phase (shiftedPhysicalMap R (C.nativeStrip R hR).map) = 0) ∧
    (shiftedPhysicalMap (-R) (C.nativeStrip R hR).map ∈ S.right_domain ∧
      S.right_phase (shiftedPhysicalMap (-R) (C.nativeStrip R hR).map) = 0) := by
  have hLeft := S.left_pullback ⟨R, C.frames_start_le.trans hR⟩ hS
    (C.correction R hR) (C.correction_mem_region R hR)
  have hRight := S.right_pullback ⟨R, C.frames_start_le.trans hR⟩ hS
    (C.correction R hR) (C.correction_mem_region R hR)
  have hZero := hSlice R hR
  exact ⟨⟨hLeft.1, hLeft.2.trans hZero.1⟩, ⟨hRight.1, hRight.2.trans hZero.2⟩⟩

/-- Equality to an arbitrarily translated physical map transports both
exact phase zeros, before any small-shift or neck-uniqueness argument. -/
theorem physicalPhase_equations_of_translation (C : PairCorrectionFamily W)
    (S : OriginalPairPhysicalPhaseSlices W) (hSlice : C.HasPhysicalSlices S)
    (R : ℝ) (hR : C.threshold ≤ R) (hS : S.neck ≤ R)
    (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)) (a : ℝ)
    (hm : (C.nativeStrip R hR).map = compactStripShift a m) :
    (shiftedPhysicalMap (R - a) m ∈ S.left_domain ∧
      S.left_phase (shiftedPhysicalMap (R - a) m) = 0) ∧
    (shiftedPhysicalMap (-R - a) m ∈ S.right_domain ∧
      S.right_phase (shiftedPhysicalMap (-R - a) m) = 0) := by
  simpa only [hm, shiftedPhysicalMap_compactStripShift] using
    C.physicalPhase_equations S hSlice R hR hS

end PairCorrectionFamily

namespace StageCorrectionFamily

/-- Slice membership on the complete original carrier, including the base
stage. The general-family projection keeps the actual selected zeros. -/
def HasPhysicalSlices (C : StageCorrectionFamily P hw)
    (S : ∀ b : AllStageBrokenConfigurations G φ P,
      OriginalPairPhysicalPhaseSlices (retainedFrames G φ hw b.left.val b.right.val)) : Prop :=
  ∀ b, (C.toPair b).HasPhysicalSlices (S b)

end StageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
