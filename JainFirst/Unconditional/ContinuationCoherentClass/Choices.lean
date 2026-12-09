module

public import JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication

/-!
# Data of an original matched breaking

These records store only the original component strips and their full
matching chord. They impose no class equation, correction, convergence,
or new geometric hypothesis. They index the finite allowed carrier in
the common-neck consumer, including heterogeneous continuation problems.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Data

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Original negative matched pair, with its complete outer input and
the two autonomous chord paths. No conclusion is stored in this record. -/
structure NegativeBreakingChoice (K : ContinuationData form)
    (lower upper : ChordInterval → Set M) (P : StripData form) (L₀ L₁ : Set M) where
  input : C(ChordInterval, M)
  middle : HamiltonianChord P L₀ L₁
  output : HamiltonianChord P L₀ L₁
  continuation : ContinuationStrip K lower upper input middle.val
  autonomous : Strip P middle output

/-- Original positive matched pair, with the original component order
and complete outer output path. -/
structure PositiveBreakingChoice (K : ContinuationData form)
    (lower upper : ChordInterval → Set M) (P : StripData form) (L₀ L₁ : Set M) where
  output : C(ChordInterval, M)
  middle : HamiltonianChord P L₀ L₁
  input : HamiltonianChord P L₀ L₁
  continuation : ContinuationStrip K lower upper middle.val output
  autonomous : Strip P input middle

end Data

section Compact

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

attribute [local instance] compactFramesJetProper

variable {K : ContinuationData form} {Pm Pp : StripData form}
  {L₀ L₁ : Set M} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}

/-- A choice from either original compact breaking carrier. The supplied
frame family fixes the actual analytical data but is not selected here. -/
def CompactBreakingChoice
    (_T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) : Type :=
  NegativeBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pm L₀ L₁ ⊕
    PositiveBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pp L₀ L₁

/-- At an admitted neck every literal native recovery of every original
regional state has the original signed component sum. The existential
proof of admission prevents a vacuous assertion below the frame start. -/
def CompactBreakingClassAt
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) :
    CompactBreakingChoice T → ℝ → Prop
  | Sum.inl q, R =>
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) q.input q.output.val,
        g.map = (t.frames R hR).tube.map b →
          g.polygonClass = q.autonomous.toContinuation.polygonClass + q.continuation.polygonClass
  | Sum.inr q, R =>
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) q.input.val q.output,
        g.map = (t.frames R hR).tube.map b →
          g.polygonClass = q.continuation.polygonClass + q.autonomous.toContinuation.polygonClass

/-- The proved compact action supplies the full native class tail of
each original chosen breaking, with its original frames and maps. -/
theorem CompactClassAddition.choice_tail
    {T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp}
    (h : CompactClassAddition T) (q : CompactBreakingChoice T) :
    ∀ᶠ R : ℝ in atTop, CompactBreakingClassAt T q R := by
  cases q with
  | inl q =>
    filter_upwards [(h.1 q.input q.middle q.output q.continuation q.autonomous).native_class_add,
      eventually_ge_atTop (T.negative q.input q.middle q.output q.continuation q.autonomous).start]
      with R hClass hR
    exact ⟨hR, hClass hR⟩
  | inr q =>
    filter_upwards [(h.2 q.output q.middle q.input q.continuation q.autonomous).native_class_add,
      eventually_ge_atTop (T.positive q.output q.middle q.input q.continuation q.autonomous).start]
      with R hClass hR
    exact ⟨hR, hClass hR⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] movingFramesFeatureBaseNormedGroup movingFramesFeatureBaseNormedSpace
  movingFramesFeatureNormedSpace movingFramesFeatureDerivativeNormedSpace
  movingFramesJetNormedSpace movingFramesJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm IM Target} {K : ContinuationData form}
  {lower : ChordInterval → Set Target} {High Low Lm Lp : Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
  {δ : ℝ} {Pm Pp : StripData form}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord Pm Lm High, ChordFlowCoordinates Pm Lm High x.val Xm}
  {Cp : ∀ x : HamiltonianChord Pp Lp High, ChordFlowCoordinates Pp Lp High x.val Xp}

/-- Either original moving breaking, keeping the analytic track and the
two potentially different endpoint lower labels. -/
def MovingBreakingChoice
    (_T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp) : Type :=
  NegativeBreakingChoice K lower (fun _ ↦ High) Pm Lm High ⊕
    PositiveBreakingChoice K lower (fun _ ↦ High) Pp Lp High

/-- Native class addition for the literal moving recovery, read in the
original fixed coefficient labels. Its analytic lower trace is retained. -/
def MovingBreakingClassAt
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) :
    MovingBreakingChoice T → ℝ → Prop
  | Sum.inl q, R =>
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ High) q.input q.output.val,
        g.map = (t.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView (fun _ ↦ hLm) q.autonomous.toContinuation).polygonClass +
              (coefficientView hLo q.continuation).polygonClass
  | Sum.inr q, R =>
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ High) q.input.val q.output,
        g.map = (t.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView hLo q.continuation).polygonClass +
              (coefficientView (fun _ ↦ hLp) q.autonomous.toContinuation).polygonClass

/-- The actual moving class theorem supplies this native tail for each
chosen original breaking, before any regional state is selected. -/
theorem MovingClassAddition.choice_tail
    {T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp}
    {hLm : Lm ⊆ Low} {hLp : Lp ⊆ Low} {hLo : ∀ s, lower s ⊆ Low}
    (h : MovingClassAddition T hLm hLp hLo) (q : MovingBreakingChoice T) :
    ∀ᶠ R : ℝ in atTop, MovingBreakingClassAt T hLm hLp hLo q R := by
  cases q with
  | inl q =>
    filter_upwards [(h.1 q.input q.middle q.output q.continuation q.autonomous).native_class_add,
      eventually_ge_atTop (T.negative q.input q.middle q.output q.continuation q.autonomous).start]
      with R hClass hR
    exact ⟨hR, hClass hR⟩
  | inr q =>
    filter_upwards [(h.2 q.output q.middle q.input q.continuation q.autonomous).native_class_add,
      eventually_ge_atTop (T.positive q.output q.middle q.input q.continuation q.autonomous).start]
      with R hClass hR
    exact ⟨hR, hClass hR⟩

end Moving

end JainFirst.Unconditional.ContinuationCoherentClass
