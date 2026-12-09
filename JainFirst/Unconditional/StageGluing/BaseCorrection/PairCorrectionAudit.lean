module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.PairCorrection

/-!
# Audit of `BaseCorrection/PairCorrection.lean` (C2 skeleton)

One enforced axiom guard per public theorem, and an `example` showing the base pair correction from the
base uniform right inverse with no further hypothesis: the only hypothesis besides the stage weight is
`hInv`, the exact shape of the conclusion of
`NativeBaseStageRetained.exists_baseRetainedRightInverse_of_exteriorOnto` at
`W = retainedFrames G φ hw u v` (to be supplied by package O5).
-/

@[expose] public noncomputable section

open Filter

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.PairCorrectionAudit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (CorrectedAt)
open JainFirst.Unconditional.StageGluing.RightInverse (HasRightInverseLE)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance bc1PairCorrectionAuditFactOneLeFour : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrectionRate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrectionRate_spec

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrectionRate_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrectionRate_pos

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrection_threshold_of_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseCorrection_threshold_of_rightInverse

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection_of_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection_of_rightInverse

/-- The base pair correction, with the base uniform right inverse as the only hypothesis besides the
stage weight. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅)
    (hInv : ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r
            (C * Real.exp (-(κ * R))) :=
  basePairCorrection_of_rightInverse G φ P hw input middle output hInv

end JainFirst.Unconditional.StageGluing.BaseCorrection.PairCorrectionAudit
