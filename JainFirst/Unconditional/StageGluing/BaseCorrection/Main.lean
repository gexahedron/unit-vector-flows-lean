module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Assembly
public import JainFirst.Unconditional.StageGluing.BaseCorrection.ErrorTransfer
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Base

/-!
# Action `strip-gluing--stage-completed-correction`: closed

Campaign `bcc`, closing module. The two packages that the assembly (`Assembly.lean`) takes as hypotheses are proved:

* O5 `BaseSectionOnto` — `Onto.baseSectionOnto` (`Onto/Base.lean`; chart independence O4 of `Onto/Bridge.lean` at
  the base ambient data);
* C1 `BaseErrorForEvery` — `baseErrorForEvery` (`ErrorTransfer.lean:131`).

Hence (`stageCompletedCorrection_of_packages`, `Assembly.lean:306`; its Newton step at `∅` is
`basePairCorrection_of_rightInverse` of `PairCorrection.lean`) the action holds in both frozen forms
(`InterfacesBase.lean`): `stageCompletedCorrection` (hypothesis form: every hypothesis is a conclusion of a proved
node) and `stageCompletedCorrectionOrder` (order-of-choices form, no hypothesis beyond the generic axes). Corollaries
at the base stage: both premises of `exists_baseRetainedRightInverse_of_exteriorOnto`
(`surjective_baseExteriorLeft`, `surjective_baseExteriorRight`) for every exterior model of every retained framed
family, and the base right inverse on the retained framed family (`baseRetainedRightInverse`), with no onto premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.RightInverse (HasRightInverseLE)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained (ExteriorModels)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseCorrectionMainFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Action `strip-gluing--stage-completed-correction`, hypothesis form** (frozen `StageCompletedCorrection`,
`InterfacesBase.lean:218`): for the original local packet at a weight below the base model cap, every member with
its weight and regular retained sections has one rate, inverse bound, constant, radius and neck threshold for the whole
finite carrier of matching broken pairs (base stage included). -/
theorem stageCompletedCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageCompletedCorrection G φ :=
  (stageCompletedCorrection_of_packages G φ (Onto.baseSectionOnto G φ) (baseErrorForEvery G φ)).1

/-- **Action `strip-gluing--stage-completed-correction`, order-of-choices form** (frozen
`StageCompletedCorrectionOrder`, `InterfacesBase.lean:231`). -/
theorem stageCompletedCorrectionOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageCompletedCorrectionOrder G φ :=
  (stageCompletedCorrection_of_packages G φ (Onto.baseSectionOnto G φ) (baseErrorForEvery G φ)).2

/-- **The left premise** of `exists_baseRetainedRightInverse_of_exteriorOnto`, for every exterior model. -/
theorem surjective_baseExteriorLeft {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Surjective Mo.left.linearization :=
  surjective_baseExteriorLeft_of_onto G φ (Onto.baseSectionOnto G φ) hε hπ hPacket hcap hd P hw W Mo

/-- **The right premise** of `exists_baseRetainedRightInverse_of_exteriorOnto`, for every exterior model. -/
theorem surjective_baseExteriorRight {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Surjective Mo.right.linearization :=
  surjective_baseExteriorRight_of_onto G φ (Onto.baseSectionOnto G φ) hε hπ hPacket hcap hd P hw W Mo

/-- **The base right inverse on the retained framed family**, unconditionally: a bound `M > 0`, fixed before the
neck length, such that for all large `R` the splice derivative of `(retainedFrames G φ hw u v).restored R hR` has a
right inverse of norm at most `M`. -/
theorem baseRetainedRightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
      HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M :=
  baseRetainedRightInverse_of_onto G φ (Onto.baseSectionOnto G φ) hε hπ hPacket hcap hd P hw u v

/-- **The correction of one base broken pair** (frozen `BasePairCorrection`, package C2). -/
theorem basePairCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BasePairCorrection G φ :=
  basePairCorrection_of G φ (Onto.baseSectionOnto G φ) (baseErrorForEvery G φ)

end JainFirst.Unconditional.StageGluing.BaseCorrection
