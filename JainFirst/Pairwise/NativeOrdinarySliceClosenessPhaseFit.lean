module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
import all JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
import all JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout

/-! The two original scalar phase tests on the coefficient section's
actual source are just the published native tests transported across
the literal plane equality. No new phase or chart is selected. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
  {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m}
  {W : RetainedFrames G φ hw u v}

local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)
set_option quotPrecheck false in
local notation "ActualPlanes" R:max =>
  mixedStageCompatibleCoreSpatialPlanes G φ (B R).auxiliaryAxes
    (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (B R).transport

/-- The published pair of original covectors written in the coefficient
source used by the broken-face coverage consumer. -/
def coefficientPhasePair (C : OriginalPairPhysicalPhaseSlices W) (R : NeckRay W) :
    StripW1p δ (ActualPlanes R) 4 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![
    (C.left_functional R).comp (literalCoefficientState W R).symm.toContinuousLinearMap,
    (C.right_functional R).comp (literalCoefficientState W R).symm.toContinuousLinearMap]

/-- A represented strip whose two physical tests vanish is a zero of
the original coefficient-source phase pair. -/
theorem coefficientPhasePair_eq_zero_of_actual_phases
    (C : OriginalPairPhysicalPhaseSlices W) (R : NeckRay W) (hR : C.neck ≤ R.val)
    (w : Strip (P.data s) i o) (x : StripW1p δ (ActualPlanes R) 4)
    (hx : x ∈ (B R).coefficientSection.tube.region)
    (hMap : (B R).coefficientSection.tube.map x = w.map)
    (hLeft : C.left_phase (shiftedPhysicalMap R.val w.map) = 0)
    (hRight : C.right_phase (shiftedPhysicalMap (-R.val) w.map) = 0) :
    C.coefficientPhasePair R x = 0 := by
  let y := (literalCoefficientState W R).symm x
  have he : literalCoefficientState W R y = x := (literalCoefficientState W R).apply_symm_apply x
  have hxy : literalCoefficientState W R y ∈ (B R).coefficientSection.tube.region := by rw [he]; exact hx
  have hy : y ∈ (B R).nativeChart.region := (literalCoefficientState_mem_region W R y).1 hxy
  have hyMap : (B R).nativeChart.map y = w.map := by
    have H := coefficientState_map R y
    rw [he,hMap] at H
    exact H.symm
  have hl := (C.left_pullback R hR y hy).2
  have hr := (C.right_pullback R hR y hy).2
  rw [hyMap,hLeft] at hl
  rw [hyMap,hRight] at hr
  funext j
  fin_cases j
  · exact hl.symm
  · exact hr.symm

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.coefficientPhasePair_eq_zero_of_actual_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.coefficientPhasePair_eq_zero_of_actual_phases
