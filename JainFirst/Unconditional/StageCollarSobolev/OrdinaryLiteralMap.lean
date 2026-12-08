module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes

/-! The retained ordinary collar's native map is the very same map evaluated
in its original completed coefficient tube after the projection-only
identification of the moving trace planes. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

/-- The native chart evaluates the literal coefficient state in the original
restored tube, preserving the original map on the full compactified strip. -/
theorem literalCoefficientState_map (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) :
    (B R).nativeChart.map x =
      (B R).coefficientSection.tube.map (literalCoefficientState W R x) := by
  simp only [literalCoefficientState, stripPlanesCongr,
    literalPlanes, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalCoefficientState_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.literalCoefficientState_map
