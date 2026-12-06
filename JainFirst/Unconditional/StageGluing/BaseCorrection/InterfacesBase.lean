module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Interfaces
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
public import JainFirst.Unconditional.StageGluing.Correction.Main

/-!
# Base stage of `strip-gluing--stage-completed-correction`: frozen statements, part 2 (no proofs)

Campaign `bcc` (survey `research/agents/stage_gluing/base_correction/PLAN.md`). Statements that depend on the base
model cap `BaseModelWeightCap` (`NativeBaseStageRetainedInverseWeight.lean:49`), the original local packet
`OriginalLocalPacket` (`NativeBaseStageOriginalPacket.lean`), the retained corrections of the proper stages
(`retainedCorrection`, `Correction/Main.lean:273`) and the proper-stage broken carrier
`ProperStageBrokenConfigurations` (`NativeRestoredStageCorrectionFinite.lean:76`, reused, not redefined):

* `BaseSectionOnto` (package **O5**): the two premises of `exists_baseRetainedRightInverse_of_exteriorOnto`, for every
  completed physical section of every base strip;
* `BasePairCorrection` (package **C2**): the correction of one base broken pair (the shape of
  `Correction.PairCorrection` at `s = ∅`);
* the complete finite carrier `AllStageBrokenConfigurations` (package **C3** proves its finiteness and the common
  constants; see `Assembly.lean` for what is already reduced);
* `CommonCorrection`, `StageCompletedCorrection`, `StageCompletedCorrectionOrder` (package **C4**, the action).

Order of choices of the action (statement of `strip-gluing--stage-completed-correction`): the joint initial selector
(`selectedWeightOrder_with_originalPacket_baseModels`, `NativeBaseStageRetainedInverseSelection.lean:39`) fixes the
cap, the local packet, the weight `δ` below the base model cap and the original local packet; the member `P` is then
chosen by `mixed-regularity` (`mixedRegularityAll`); one rate `κ`, inverse bound `M`, constant `C`, radius `r` and neck
threshold `R₀` are chosen for the whole finite carrier; for every member of the carrier and every `R ≥ R₀` the
retained restored preglue has a zero of its literal restored-offset completed equation with these constants, and at
`s ≠ ∅` this zero (and its right inverse) is literally the retained correction of
`strip-gluing--stage-pair-correction`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Pairwise.NativeRestoredStage (ProperStageBrokenConfigurations)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection CorrectedAt retainedCorrection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseCorrectionInterfacesBaseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## O5: the two premises -/

/-- **Package O5 (`Onto/Base.lean`).** For the original local packet at the weight `δ` below the base model cap
(`OriginalLocalPacket`, `BaseModelWeightCap`, `δ < cap`; all three are conclusions of the joint initial selector
`selectedWeightOrder_with_originalPacket_baseModels`), every member `P`, every actual base strip `u` of `P(∅)`, every
axes `b` with the base Hamiltonian and every completed physical section `C` of `u` at `δ` whose frame has certified
tails: the linearization of `C` is onto. In particular (`Assembly.lean`) both premises
`Surjective Mo.left.linearization`, `Surjective Mo.right.linearization` of
`exists_baseRetainedRightInverse_of_exteriorOnto` (`NativeBaseStageRetainedInverse.lean:45`) hold for every
`Mo : ExteriorModels W` of every `W : RetainedFrames G φ hw u v` at `∅`.

Route (survey §2): package O4 (`SpatialChartIndependenceH`) with `i = sphereProductInclusion (Dart E)`
(`norm_mvfderiv_sphereProductInclusion`), `Jt = roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure`,
`X = fun p ↦ spatialAmbientHeightField (Dart E) b p.2`; the regular source chart from
`baseStage_nativeRegular_all_of_localPacket` (`NativeBaseStageRegularProduct.lean:97`, with
`originalLocalPacket_nativeFields`); the target `C.tube` with `C.realized`, `C.map_zero`, `C.hasFDerivAt`; Fredholmness
from `isFredholm_baseSection` (`NativeBaseStageRetainedExteriorInverseFredholm.lean:40`). No `StageWeight` is needed. -/
def BaseSectionOnto {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters},
    OriginalLocalPacket εL hε hπ rate δ F aL → BaseModelWeightCap G φ εL cap → δ < cap →
    ∀ (P : OrdinaryStageFamily G φ axes F aL) {i o : mixedStageChord G (P.data ∅) ∅}
      (u : Strip (P.data ∅) i o) (b : Dart E → Vec3),
      (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian →
    ∀ C : CompletedPhysicalSection G φ b u δ,
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) d)
        (C.frame.coords d).matrix) →
      Surjective C.linearization

/-! ## C2: the correction of one base pair -/

/-- **Package C2 (`PairCorrection.lean`).** At the base stage `∅`, for the original local packet at `δ` below the
base model cap, every member `P` with its weight `hw` and every chord triple: a rate `κ > 0` chosen before the pair;
for every matching broken pair `(u, v)` a right-inverse bound `M > 0`, a constant `C ≥ 0` and a radius `r > 0` chosen
before the neck length, such that for all sufficiently large `R` the retained restored preglue
`(retainedFrames G φ hw u v).restored R hR` is corrected (`Correction.CorrectedAt`: a right inverse `Q` of norm at most
`M` of the derivative at the centre of the literal restored equation, the closed ball of radius `r` in the coordinate
region, and a zero `x` of the restored equation in that ball, in `Q.range`, of norm at most `C e^{-κR}`, unique there).
`Correction.PairCorrection` (`Correction/Interfaces.lean`) at `s = ∅`. Route: `exists_correction_threshold`
(`Correction/Main.lean:129`) with the base right inverse (`Assembly.baseRetainedRightInverse_of_onto`, from O5), the
stage-generic nonlinear estimate `retainedFrames_remainderEstimate` (`Frames/Main.lean:102`) and C1
(`BaseErrorForEvery`). -/
def BasePairCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters},
    OriginalLocalPacket εL hε hπ rate δ F aL → BaseModelWeightCap G φ εL cap → δ < cap →
    ∀ (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
      (input middle output : mixedStageChord G (P.data ∅) ∅),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
        ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
            CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r (C * Real.exp (-(κ * R)))

/-! ## The complete finite carrier of required matching broken pairs -/

/-- The base part of the carrier: all three original base chords and the two complete original isolated quotient
fibres (the same shape as `ProperStageBrokenConfigurations` at `∅`). -/
abbrev BaseBrokenConfigurations {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) :=
  Σ input : mixedStageChord G (P.data ∅) ∅,
    Σ output : mixedStageChord G (P.data ∅) ∅,
      Σ middle : mixedStageChord G (P.data ∅) ∅,
        IsolatedStrip middle output × IsolatedStrip input middle

/-- **The complete finite carrier of required matching broken pairs** at all stages: every nonempty stage (Codex's
`ProperStageBrokenConfigurations`, reused) and the base stage (`BaseBrokenConfigurations`); for each, the three full
original chords and the two complete original isolated quotient fibres. Finite by `chordFiniteness` and
`originalPacket_retainedRegular_allStage_isolated_finite` (`NativeSelectedStageCompactnessAllStages.lean:42`). -/
abbrev AllStageBrokenConfigurations {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) :=
  ProperStageBrokenConfigurations G φ P ⊕ BaseBrokenConfigurations G φ P

namespace AllStageBrokenConfigurations

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

/-- The stage of a member of the carrier. -/
def stage : AllStageBrokenConfigurations G φ P → Finset E
  | .inl b => b.1.val
  | .inr _ => ∅

/-- Its input chord. -/
def input : (b : AllStageBrokenConfigurations G φ P) → mixedStageChord G (P.data b.stage) b.stage
  | .inl b => b.2.1
  | .inr b => b.1

/-- Its output chord. -/
def output : (b : AllStageBrokenConfigurations G φ P) → mixedStageChord G (P.data b.stage) b.stage
  | .inl b => b.2.2.1
  | .inr b => b.2.1

/-- Its middle chord. -/
def middle : (b : AllStageBrokenConfigurations G φ P) → mixedStageChord G (P.data b.stage) b.stage
  | .inl b => b.2.2.2.1
  | .inr b => b.2.2.1

/-- The left representative (`middle → output`), fixed by the original quotient point before every neck length;
at `s ≠ ∅` it is `ProperStageBrokenConfigurations.leftRepresentative`. -/
def left : (b : AllStageBrokenConfigurations G φ P) →
    {u : Strip (P.data b.stage) b.middle b.output // u.Nonstationary}
  | .inl b => b.leftRepresentative
  | .inr b => Quotient.out b.2.2.2.1.val

/-- The right representative (`input → middle`); at `s ≠ ∅` it is
`ProperStageBrokenConfigurations.rightRepresentative`. -/
def right : (b : AllStageBrokenConfigurations G φ P) →
    {v : Strip (P.data b.stage) b.input b.middle // v.Nonstationary}
  | .inl b => b.rightRepresentative
  | .inr b => Quotient.out b.2.2.2.2.val

end AllStageBrokenConfigurations

/-! ## C4: the action -/

/-- **The common-constants conclusion of the action for one member** `P` with weight `hw` and regular retained
sections `hreg`: one rate `κ > 0`, inverse bound `M > 0`, constant `C ≥ 0`, radius `r > 0` and neck threshold `R₀`
for the whole carrier, past the start of every retained framed family of the carrier; for every member `b` of the
carrier, every `R ≥ R₀` and every `hR`, the retained restored preglue of the representatives of `b` at `R` has a right
inverse `Q` and a zero `x` of its literal restored-offset completed equation with `IsCorrection … M r (C e^{-κR}) Q x`;
at the stages `s ≠ ∅` these are literally the retained inverse and correction of
`strip-gluing--stage-pair-correction` (`(retainedCorrection hw hreg hs u v).inverse R _` and `.correction R _`). -/
def CommonCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) : Prop :=
  ∃ κ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∃ R₀ : ℝ,
    (∀ b : AllStageBrokenConfigurations G φ P,
      (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R₀) ∧
    ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), R₀ ≤ R →
      ∀ hR : (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R,
        ∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
            StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4)
          (x : StripW1p δ
            ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4),
          IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R hR) M r
            (C * Real.exp (-(κ * R))) Q x ∧
          ∀ hs : b.stage ≠ ∅,
            ∃ hle : (retainedCorrection hw hreg hs b.left.val b.right.val).start ≤ R,
              Q = (retainedCorrection hw hreg hs b.left.val b.right.val).inverse R hle ∧
                x = (retainedCorrection hw hreg hs b.left.val b.right.val).correction R hle

/-- **Action `strip-gluing--stage-completed-correction`, hypothesis form.** For the original local packet at a
weight `δ` below the base model cap, every member `P` with its weight `hw` and regular retained sections at the stages
`s ≠ ∅` (`AllStripsRegular`, node `mixed-regularity`) has the common-constants correction of the whole carrier
(`CommonCorrection`). Every hypothesis is a conclusion of a proved node (joint selector, `mixed-regularity`). -/
def StageCompletedCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters},
    OriginalLocalPacket εL hε hπ rate δ F aL → BaseModelWeightCap G φ εL cap → δ < cap →
    ∀ (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
      (hreg : AllStripsRegular G φ P hw), CommonCorrection P hw hreg

/-- **Action `strip-gluing--stage-completed-correction`, order-of-choices form.** For axes generic for all stages:
a cap; for every local height `εL` the joint initial selector's rate, weight `δ` below the cap, local packet `(F, aL)`
with the original local packet at `δ`, a base model cap above `δ` and the weight of every member; then for every
member `P₀` a member `P` (equal to `P₀` off the height stages, in particular at `∅`) such that for its weight its
retained sections are regular and the common-constants correction of the whole carrier holds. -/
def StageCompletedCorrectionOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ axes : Dart E → Vec3, GenericHeightAxes G φ axes →
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
          ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            (∃ baseCap : ℝ, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            ∀ P₀ : OrdinaryStageFamily G φ axes F aL,
              ∃ P : OrdinaryStageFamily G φ axes F aL,
                (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
                ∀ hw : StageWeight G φ P δ,
                  ∃ hreg : AllStripsRegular G φ P hw, CommonCorrection P hw hreg

end JainFirst.Unconditional.StageGluing.BaseCorrection
