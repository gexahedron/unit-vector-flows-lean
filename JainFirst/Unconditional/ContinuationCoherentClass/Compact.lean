module

public import JainFirst.Unconditional.ContinuationCoherentClass.Regional
public import JainFirst.Unconditional.ContinuationPreglueClass.NegativeCompactReadout
public import JainFirst.Unconditional.ContinuationPreglueClass.PositiveCompactReadout
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing

/-!
# Class addition on the full retained compact regions

Compose the released, actual preglue-to-sewing comparison with the radial
homotopy in the supplied tube. The resulting tail works simultaneously
for every regional correction state. In particular it applies to the
same coherent family without using its decay, inverse or phase clauses.
The two signs retain their original order of components and full chords.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {L₀ L₁ : Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- A single eventual tail on the original negative frame family, before
any regional state is chosen. Its signed class is the original autonomous
component followed by the unchanged continuation component. -/
def NegativeClassAddition
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels L₀ L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ (T.full_boundary R hR hb s).1)
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        u.toContinuation.polygonClass + w.polygonClass

/-- The positive tail retains the opposite geometric order of the same
two original components. -/
def PositiveClassAddition
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels L₀ L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ (T.full_boundary R hR hb s).1)
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        w.polygonClass + u.toContinuation.polygonClass

/-- The fixed-compact negative preglue comparison and the literal radial
homotopy give class addition for every state of the unchanged region. -/
theorem negativeClassAddition [CompactSpace M] [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) :
    NegativeClassAddition T := by
  have hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop T.start).mono fun R hR ↦ T.preglue_at.at_length R hR
  filter_upwards [ContinuationPreglueClass.eventually_negativePreglue_signedClass_add
    C w u retr hc₀ hc₁ hAt] with R hClass
  intro hR b hb
  exact (negative_regional_signedClass_eq_preglue T R hR
    (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) hb).trans
      (hClass (T.preglue_at.at_length R hR))

/-- The same argument for positive breaking, with its original component
ordering and full input/output paths. -/
theorem positiveClassAddition [CompactSpace M] [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) :
    PositiveClassAddition T := by
  have hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop T.start).mono fun R hR ↦ T.preglue_at.at_length R hR
  filter_upwards [ContinuationPreglueClass.eventually_positivePreglue_signedClass_add
    C w u retr hc₀ hc₁ hAt] with R hClass
  intro hR b hb
  exact (positive_regional_signedClass_eq_preglue T R hR
    (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) hb).trans
      (hClass (T.preglue_at.at_length R hR))

/-- Read the negative regional class identity on any native recovery of
that exact state. The map equality retains the state, frame, weight,
physical equation and full original endpoints. -/
theorem NegativeClassAddition.native_class_add
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    {T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u}
    (h : NegativeClassAddition T) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input y.val,
        g.map = (T.frames R hR).tube.map b →
          g.polygonClass = u.toContinuation.polygonClass + w.polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  rw [← hg] at he
  exact (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass g).trans he

/-- The corresponding original native class identity on positive
recoveries, with no change of representative or coefficient labels. -/
theorem PositiveClassAddition.native_class_add
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    {T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u}
    (h : PositiveClassAddition T) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) y.val output,
        g.map = (T.frames R hR).tube.map b →
          g.polygonClass = w.polygonClass + u.toContinuation.polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  rw [← hg] at he
  exact (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass g).trans he

end JainFirst.Unconditional.ContinuationCoherentClass
