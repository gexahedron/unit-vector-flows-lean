module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.ErrorTransfer

/-!
# Audit of `BaseCorrection/ErrorTransfer.lean` (C1)

One enforced axiom guard per public theorem, and `example`s showing that the base error transfer is
proved with no hypothesis beyond the stage weight, in the shape the base copy of
`Correction.exists_correction_threshold` consumes (the shape of `RightInverse.RestoredErrorForEvery`
with the literal stage `∅` in place of `s ≠ ∅`).
-/

@[expose] public noncomputable section

open Filter

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.ErrorTransferAudit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance bc1ErrorTransferAuditFactOneLeFour : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.exists_basePregluePacket_of_originalConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.exists_basePregluePacket_of_originalConstruction

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.basePregluePacket_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.basePregluePacket_map_eq

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseRestoredPreglue_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseRestoredPreglue_map_eq

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseRestoredPreglue_centre_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseRestoredPreglue_centre_norm_eq

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseErrorForEvery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseErrorForEvery

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.errorForEvery_of_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.errorForEvery_of_eq_empty

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedFrames_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedFrames_error

/-- The frozen interface statement of package C1 (`BaseCorrection/Interfaces.lean`) is proved with no
hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BaseErrorForEvery G φ :=
  baseErrorForEvery G φ

/-- The base error transfer for every member, weight and base chord triple, with no hypothesis beyond
the stage weight: the exact shape of `RightInverse.RestoredErrorForEvery` at the literal stage `∅`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
        ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) :=
  baseErrorForEvery G φ P hw input middle output

/-- The same with `s = ∅` in place of the proper-stage hypothesis `s ≠ ∅`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s = ∅)
    (input middle output : mixedStageChord G (P.data s) s) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
        ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) :=
  errorForEvery_of_eq_empty G φ P hw s hs input middle output

/-- The bound for the retained restored preglue of the uniformly framed family at the base stage. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        ‖((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap 0‖ ≤
          K * Real.exp (-(κ * R)) :=
  baseRetainedFrames_error hw input middle output

/-- Map uniqueness for two restored preglues of one base pair and neck length, at any two weights. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL}
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R δ δ' : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (B' : RestoredPreglue G φ P u v R δ') :
    B.map = B'.map :=
  baseRestoredPreglue_map_eq B B'

end JainFirst.Unconditional.StageGluing.BaseCorrection.ErrorTransferAudit
