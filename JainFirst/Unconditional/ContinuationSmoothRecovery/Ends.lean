module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Floer.StripParameterTopology

/-!
# Original boundary tracks and complete chord limits

These are properties of the literal retained maps, before the weak equation
is used. The compactified end faces are fixed for every state. At a regional
state the finite boundary lines lie on the given tracks; the original
preglue supplies the four corners without requiring closedness of the tracks.
The end convergence is uniform in the full chord time variable.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- Every retained map has the exact full chord paths as its limits,
uniformly over the entire time interval. No equation or native membership
is assumed. The output is the negative end and input the positive end. -/
theorem FramedSectionAt.full_chord_limits
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (b : StripW1p δ W.planes 4) :
    TendstoUniformly (fun s (t : ChordInterval) ↦ W.tube.map b (stripParameter s, t))
      (fun t ↦ output t) atBot ∧
    TendstoUniformly (fun s (t : ChordInterval) ↦ W.tube.map b (stripParameter s, t))
      (fun t ↦ input t) atTop := by
  have hOutput : (fun t : ChordInterval ↦ W.tube.map b (chordStart, t)) =
      (fun t ↦ output t) := funext fun t ↦ (W.full_ends b t).1
  have hInput : (fun t : ChordInterval ↦ W.tube.map b (chordFinish, t)) =
      (fun t ↦ input t) := funext fun t ↦ (W.full_ends b t).2
  constructor
  · rw [← hOutput]
    exact tendstoUniformly_stripMap_atBot (W.tube.map b)
  · rw [← hInput]
    exact tendstoUniformly_stripMap_atTop (W.tube.map b)

/-- The regional state's full compactified boundary lies on the original
tracks. Its finite boundary values come from the tube; its corner values
are literally those of the given centre. -/
theorem FramedSectionAt.full_boundary_of_centre
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hLower : ∀ c, centre (c, chordStart) ∈ lower c)
    (hUpper : ∀ c, centre (c, chordFinish) ∈ upper c)
    {b : StripW1p δ W.planes 4} (hb : b ∈ W.tube.region) :
    ∀ c, W.tube.map b (c, chordStart) ∈ lower c ∧
      W.tube.map b (c, chordFinish) ∈ upper c := by
  have hStart (t : ChordInterval) : W.tube.map b (chordStart, t) = centre (chordStart, t) :=
    ((W.full_ends b t).1.trans (W.full_ends 0 t).1.symm).trans
      (congrArg (fun m : C(Square, M) ↦ m (chordStart, t)) W.centre_map)
  have hFinish (t : ChordInterval) : W.tube.map b (chordFinish, t) = centre (chordFinish, t) :=
    ((W.full_ends b t).2.trans (W.full_ends 0 t).2.symm).trans
      (congrArg (fun m : C(Square, M) ↦ m (chordFinish, t)) W.centre_map)
  intro c
  rcases chordInterval_cases c with rfl | rfl | ⟨s, rfl⟩
  · rw [hStart chordStart, hStart chordFinish]
    exact ⟨hLower chordStart, hUpper chordStart⟩
  · rw [hFinish chordStart, hFinish chordFinish]
    exact ⟨hLower chordFinish, hUpper chordFinish⟩
  · exact W.full_sides b hb s

section Negative

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}

/-- Exact original lower and upper tracks, including their limiting corners,
for every regional state of the supplied negative breaking frame family. -/
theorem NegativeBreakingFrames.full_boundary
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (R : ℝ) (hR : T.start ≤ R)
    {b : StripW1p δ (T.frames R hR).planes 4}
    (hb : b ∈ (T.frames R hR).tube.region) :
    ∀ c, (T.frames R hR).tube.map b (c, chordStart) ∈ lower c ∧
      (T.frames R hR).tube.map b (c, chordFinish) ∈ upper c :=
  (T.frames R hR).full_boundary_of_centre
    (T.preglue_at.at_length R hR).atLower (T.preglue_at.at_length R hR).atUpper hb

end Negative

section Positive

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}

/-- Exact original lower and upper tracks, including their limiting corners,
for every regional state of the supplied positive breaking frame family. -/
theorem PositiveBreakingFrames.full_boundary
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (R : ℝ) (hR : T.start ≤ R)
    {b : StripW1p δ (T.frames R hR).planes 4}
    (hb : b ∈ (T.frames R hR).tube.region) :
    ∀ c, (T.frames R hR).tube.map b (c, chordStart) ∈ lower c ∧
      (T.frames R hR).tube.map b (c, chordFinish) ∈ upper c :=
  (T.frames R hR).full_boundary_of_centre
    (T.preglue_at.at_length R hR).atLower (T.preglue_at.at_length R hR).atUpper hb

end Positive

end JainFirst.Unconditional.ContinuationBreakingFrames
