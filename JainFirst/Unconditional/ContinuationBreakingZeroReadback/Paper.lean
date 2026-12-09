module

public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained

/-!
# Native continuation solutions are zeros of the retained breaking sections of every required problem

Blueprint action `continuation-maps--breaking-native-zero-readback` (lane
`continuation_breaking_zero_readback`): "For any sufficiently long retained breaking preglue, every
state y in its coordinate region whose literal tube map is a native solution of K satisfies
F_b,R(y)=0 in the retained L⁴ target."

* `PaperZeroReadback … δ problem T`: for the retained data `T : RetainedPaperFrames … δ problem` of
  one required selected continuation problem (a `match` over the nine constructors of
  `PaperContinuation`, mirroring `RetainedPaperFrames` branch by branch), for every member of the
  stored family, the zero readback of the retained frames of that member
  (`CompactZeroReadback` on the eight compact constructors, `MovingZeroReadback` on
  `selectedMoving`): for every negative and every positive matched pair `(w, u)` and every neck
  length `R ≥ start` of its retained family, (native) every state of the coordinate region of the
  retained tube about the preglue whose literal tube map is a native `K`-strip with `K`'s tracks and
  the breaking's full ends, and (smooth) every state of that region whose literal map is smooth on
  the closed strip and solves `K`'s native equation a.e. on the open strip, is a zero of the
  retained restored section `(frames R hR).sectionMap` in `StripLp 4`.
* `paperZeroReadback`: this holds for EVERY retained datum `T` of the problem (also for a later
  re-selection of members of the same admissible types), from `0 ≤ δ`.
* `retainedPaperFrames_zeroReadback` (**the action**): it holds for THE retained family
  `retainedPaperFrames hQ W ordinaryAxes F aL hδ problem` of the frames lane, for every required
  problem; the only hypotheses are the parameters of `PaperContinuation` and `0 ≤ δ` (the index of
  the retained family; consumers instantiate it at the original retained weight).

The section is the ACTUAL restored section of the retained frames (completed spatial section plus the
offset, whose value at the centre is the weighted framed residual of the preglue, nonzero in
general); see Generic.lean (`physical_residual_of_restored`, `spatialSection_eq_neg_offset_of_native`).
No threshold is increased (the readback holds at every `R ≥ start`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingZeroReadback

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "Λ" => JainFirst.Analysis.HilbertParameters

-- the instances of the statement (ContinuationBreakingFrames/Interfaces.lean and Paper.lean), reused
-- so that the types agree syntactically
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- **The zero readback for one required selected continuation problem**, about its retained data
`T` (branch by branch the retained frames of `RetainedPaperFrames`): for every member of the stored
family, `CompactZeroReadback` (eight compact constructors) or `MovingZeroReadback` (`selectedMoving`)
of the retained frames of that member — every negative and every positive matched pair, every neck
length `R ≥ start`, native `K`-strips and smooth closed-strip solutions in the coordinate region are
zeros of the retained restored section in `StripLp 4`. -/
def PaperZeroReadback (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .compactPhysical _ _, T => ∀ b, CompactZeroReadback (T b)
  | .compactFinal _ _, T => ∀ b, CompactZeroReadback (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactZeroReadback (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingZeroReadback (T c)

/-- **The zero readback holds for every retained datum of every required problem** (all nine
constructors), from `0 ≤ δ`: in particular for the retained family of the frames lane and for any
later re-selection of members of the same admissible types. -/
theorem paperZeroReadback (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperZeroReadback hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | compactPhysical i Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | compactFinal i Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | incomingToOrdinary Pord s Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | selectedCompact pminus pplus i Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ compactZeroReadback hδ (T b)
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ movingZeroReadback hδ (T c)

/-- **Action `continuation-maps--breaking-native-zero-readback`.** For every weight `δ ≥ 0` (the index
of the retained family; consumers instantiate it at the original retained weight) and EVERY required
selected continuation problem (all nine constructors of `PaperContinuation`), THE retained family
`retainedPaperFrames hQ W ordinaryAxes F aL hδ problem` of `continuation-maps--breaking-uniform-frames`
satisfies the zero readback: for every member of the stored family, every negative and every
positive matched pair `(w, u)` and every neck length `R ≥ start` of the retained family of that pair,
every state of the coordinate region of the retained tube about the preglue whose literal tube map
is a native `K`-strip with `K`'s tracks and the breaking's full ends — and, more widely, every state of
that region whose literal map is smooth on the closed strip and solves `K`'s native equation a.e. on
the open strip — is a zero of the retained restored section `F_b,R` in `StripLp 4`. No hypothesis
beyond the parameters of `PaperContinuation` and `0 ≤ δ`. -/
theorem retainedPaperFrames_zeroReadback (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperZeroReadback hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  paperZeroReadback hQ W ordinaryAxes F aL hδ problem
    (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem)

end Paper

end JainFirst.Unconditional.ContinuationBreakingZeroReadback
