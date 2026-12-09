module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Ends

/-!
# The labelled class of the original regional correction

The radial path remains in the same original weighted tube region. Its
literal maps keep both complete chord paths and the physical boundary
tracks, including the four compactified corners. Reading those tracks in
the original coefficient labels gives equality with the actual preglue
class. No equation, native-strip membership, smallness estimate, second
frame selection, or inverse bound is needed along the homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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

/-- Every state in the original coordinate region has the signed class
of its literal centre. The maps of the radial homotopy retain the original
physical tracks; only their coefficient labels may be enlarged by the
given, fixed inclusions. -/
theorem framed_regional_signedClass_eq_centre
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hLower : ∀ s, centre (s, chordStart) ∈ lower s)
    (hUpper : ∀ s, centre (s, chordFinish) ∈ upper s)
    {low high : Set M}
    (hLo : ∀ s, lower s ⊆ low) (hHi : ∀ s, upper s ⊆ high)
    {b : StripW1p δ W.planes 4} (hb : b ∈ W.tube.region) :
    signedSquareClass (stripLabels low high) false true (W.tube.map b)
        (fun s ↦ hLo s ((W.full_boundary_of_centre hLower hUpper hb s).1))
        (fun s ↦ hHi s ((W.full_boundary_of_centre hLower hUpper hb s).2)) =
      signedSquareClass (stripLabels low high) false true centre
        (fun s ↦ hLo s (hLower s)) (fun s ↦ hHi s (hUpper s)) := by
  exact (ContinuationNativeClassLocalConstancy.signedSquareClass_eq_of_regional_native_readout
    W.tube hLo hHi W.full_ends
    (fun x hx ↦ W.full_boundary_of_centre hLower hUpper hx)
    hb W.centre_map rfl
    (fun s ↦ hLo s (hLower s)) (fun s ↦ hHi s (hUpper s))
    (fun s ↦ hLo s ((W.full_boundary_of_centre hLower hUpper hb s).1))
    (fun s ↦ hHi s ((W.full_boundary_of_centre hLower hUpper hb s).2))).symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The literal regional readout of the supplied negative breaking frame
has the class of that frame's original preglue, on the full retained region. -/
theorem negative_regional_signedClass_eq_preglue
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (R : ℝ) (hR : T.start ≤ R)
    {low high : Set M}
    (hLo : ∀ s, lower s ⊆ low) (hHi : ∀ s, upper s ⊆ high)
    {b : StripW1p δ (T.frames R hR).planes 4}
    (hb : b ∈ (T.frames R hR).tube.region) :
    signedSquareClass (stripLabels low high) false true ((T.frames R hR).tube.map b)
        (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
        (fun s ↦ hHi s ((T.full_boundary R hR hb s).2)) =
      signedSquareClass (stripLabels low high) false true (negativeBreakingPreglue C w u R)
        (fun s ↦ hLo s ((T.preglue_at.at_length R hR).atLower s))
        (fun s ↦ hHi s ((T.preglue_at.at_length R hR).atUpper s)) := by
  exact framed_regional_signedClass_eq_centre (T.frames R hR)
    (T.preglue_at.at_length R hR).atLower (T.preglue_at.at_length R hR).atUpper
    hLo hHi hb

/-- The same regional class identity for the supplied positive breaking
frame, with its original full exterior paths and coordinate region. -/
theorem positive_regional_signedClass_eq_preglue
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (R : ℝ) (hR : T.start ≤ R)
    {low high : Set M}
    (hLo : ∀ s, lower s ⊆ low) (hHi : ∀ s, upper s ⊆ high)
    {b : StripW1p δ (T.frames R hR).planes 4}
    (hb : b ∈ (T.frames R hR).tube.region) :
    signedSquareClass (stripLabels low high) false true ((T.frames R hR).tube.map b)
        (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
        (fun s ↦ hHi s ((T.full_boundary R hR hb s).2)) =
      signedSquareClass (stripLabels low high) false true (positiveBreakingPreglue C w u R)
        (fun s ↦ hLo s ((T.preglue_at.at_length R hR).atLower s))
        (fun s ↦ hHi s ((T.preglue_at.at_length R hR).atUpper s)) := by
  exact framed_regional_signedClass_eq_centre (T.frames R hR)
    (T.preglue_at.at_length R hR).atLower (T.preglue_at.at_length R hR).atUpper
    hLo hHi hb

end JainFirst.Unconditional.ContinuationCoherentClass
