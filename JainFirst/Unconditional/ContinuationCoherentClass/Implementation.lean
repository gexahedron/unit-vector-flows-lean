module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Ends
public import JainFirst.Unconditional.ContinuationPreglueClass.NegativeCompactReadout
public import JainFirst.Unconditional.ContinuationPreglueClass.PositiveCompactReadout
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Unconditional.ContinuationPreglueClass.NegativeNeckDisplacement
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Pairwise.HamiltonianImageContinuationWeights
public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Unconditional.ContinuationPreglueClass.NegativeCompactClocks
public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Unconditional.ContinuationJets.PaperClosedLabels
public import JainFirst.Unconditional.ContinuationJets.CentralRecovery

/-! One owned implementation; original proof bodies retain separate scopes. -/

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.Regional
   Source SHA256: 3aec825302cebd56282490bb2b6b2ad6546eebd26f14fbfc3cc921633e8ccec2 -/
section Original_Regional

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

end -- original exposed noncomputable section of Regional
end Original_Regional

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.Compact
   Source SHA256: ec41f7d63a296a4bf025661794ed3a93c60ba0a8df9cd3ff05b1a14b2c547bbe -/
section Original_Compact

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
  apply (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass g).trans
  simpa only [← hg] using he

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
  apply (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass g).trans
  simpa only [← hg] using he

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of Compact
end Original_Compact

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry
   Source SHA256: 1e66b0cbbd5ef893795034b3a37b9b8d8c3148369b9f0ed95b4dd87d3617c4ec -/
section Original_CompactGeometry

/-!
# Actual compact branes discharge the class-comparison geometry

The original nondegenerate endpoint supplies the two smooth embedded
brane presentations. Their closed supports in the compact sphere product
make those same carriers compact, so the existing tubular-retraction
theorem applies to their exact ranges. No class-comparison hypothesis is
added to the paper problem.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] compactFramesJetProper

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

/-- Retractions of the actual original compact labels are constructed
from their original embedded presentations and closed supports. -/
theorem exists_compact_label_retracts
    {P : StripData form} {L₀ L₁ : Set M}
    (frame : NondegenerateEnd P L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) :
    ∃ n : ℕ, Nonempty (SquareNeighborhoodRetracts M (EuclideanSpace ℝ (Fin n)) L₀ L₁) := by
  let _ : frame.low.model.Boundaryless := frame.low_boundaryless
  let _ : frame.high.model.Boundaryless := frame.high_boundaryless
  let _ : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  let _ : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  have hj₀ := frame.nondegenerate.1.isSmoothEmbedding
  have hj₁ := frame.nondegenerate.2.1.isSmoothEmbedding
  have hr₀ : range frame.low.embedding = L₀ := frame.low_support
  have hr₁ : range frame.high.embedding = L₁ := frame.high_support
  let _ : CompactSpace frame.low.carrier := ⟨hj₀.isEmbedding.isCompact_iff.mpr (by
    simpa only [Set.image_univ, hr₀] using hc₀.isCompact)⟩
  let _ : CompactSpace frame.high.carrier := ⟨hj₁.isEmbedding.isCompact_iff.mpr (by
    simpa only [Set.image_univ, hr₁] using hc₁.isCompact)⟩
  obtain ⟨n, ⟨ret⟩⟩ := exists_squareNeighborhoodRetracts_of_smoothEmbedding hj₀ hj₁
  refine ⟨n, ⟨?_⟩⟩
  simpa only [hr₀, hr₁] using ret

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}

/-- Both signs of every original compact breaking, with its supplied
retained frames and all regional states, have the correct signed class. -/
def CompactClassAddition
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeClassAddition (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveClassAddition (T.positive output x y w u).toPositiveBreakingFrames)

/-- Construct the comparison geometry from the original brane pair and
apply it to the caller's exact retained compact frame families. -/
theorem compactClassAddition_of_nondegenerateEnd [ProperSpace Wm] [ProperSpace Wp]
    {P : StripData form} (frame : NondegenerateEnd P L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) :
    CompactClassAddition T := by
  obtain ⟨n, ⟨ret⟩⟩ := exists_compact_label_retracts frame hc₀ hc₁
  exact ⟨fun input x y w u ↦ negativeClassAddition ret hc₀ hc₁
      (T.negative input x y w u).toNegativeBreakingFrames,
    fun output x y w u ↦ positiveClassAddition ret hc₀ hc₁
      (T.positive output x y w u).toPositiveBreakingFrames⟩

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of CompactGeometry
end Original_CompactGeometry

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeDisplacement
   Source SHA256: 8ef0f4666f29196567f493c04ce92c1339947d612633441d8f0d3a15686679b8 -/
section Original_MovingNegativeDisplacement

/-! Adapted from the verified fixed-label displacement proof; the lower analytic
track remains the original variable track. Uniform physical displacement of the literal negative splice from
the matched full chord in the retained chord-flow chart. This only uses
the original half-neck shifts, the existing cutoff and continuous ends. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "CI" => ChordInterval

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {lower : CI → Set M}
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)

variable
  (w : ContinuationStrip K lower (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)

/-- The exact in-splice physical displacement of the original negative
preglue tends uniformly to zero before any nonlinear correction. -/
theorem eventually_negativeMovingPreglue_splice_close_chord
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s + R / 2| < 1 → ∀ t : CI,
      dist (negativeBreakingPreglue C w u R (stripParameter s,t)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ := ContinuationPreglueClass.exists_negativeChordChart_small_displacement C hε
  have hHalf : Tendsto (fun R : ℝ ↦ R/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hSmall := hHalf.eventually
    (StripGluing.eventually_commonChart_neck C.chart.toOpenPartialHomeomorph
      C.center_mem C.center_zero (C.tendsto_straight_atTop u.map u.atInput)
      (C.tendsto_straight_atBot w.map w.atOutput) (half_pos hη))
  filter_upwards [hAt,hSmall] with R hR hBuffer s hs t
  let z : ℝ × ℝ := (s + R/2,t.val)
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by change -2 ≤ s + R/2; linarith,
      by change s + R/2 ≤ 2; linarith⟩, t.property⟩
  have h := hBuffer z hz
  have hL : z + (R/2,0) = ((s,t.val) : ℝ × ℝ) + (R,0) := by
    apply Prod.ext
    · change (s + R/2) + R/2 = s + R
      ring
    · rfl
  have hW : z - (R/2,0) = (s,t.val) := by
    apply Prod.ext
    · change (s + R/2) - R/2 = s
      ring
    · simp [z]
  rw [hL,hW] at h
  let u₀ := C.chart (C.straight u.map (((s,t.val) : ℝ × ℝ) + (R,0)))
  let w₀ := C.chart (C.straight w.map (s,t.val))
  let a := pregluingCutoff (s + R/2)
  let b := pregluingCutoff (-(s + R/2))
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  have hA : a ≤ 1 := pregluingCutoff_le_one _
  have hB : b ≤ 1 := pregluingCutoff_le_one _
  have hUg : ‖u₀‖ < η/2 := h.2.2.1
  have hWg : ‖w₀‖ < η/2 := h.2.2.2
  have hSmallNorm : ‖a • u₀ + b • w₀‖ < η := by
    calc
      ‖a • u₀ + b • w₀‖ ≤ ‖a • u₀‖ + ‖b • w₀‖ := norm_add_le _ _
      _ = a * ‖u₀‖ + b * ‖w₀‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ ‖u₀‖ + ‖w₀‖ := add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) hA) (mul_le_of_le_one_left (norm_nonneg _) hB)
      _ < η := by linarith only [hUg,hWg]
  have hForm : negativeBreakingPreglue C w u R (stripParameter s,t) =
      C.flow t.val (C.negativeSplice w.map u.map R (s,t.val)) := by
    simpa only [stripMap, projIcc_of_mem zero_le_one t.property,
      ChordFlowCoordinates.negativeFormula] using
      hR.formula (s,t.val) (show (s,t.val) ∈ Floer.closedStrip from t.property)
  rw [hForm, C.negativeSplice_window w.map u.map hs]
  exact hTube t (a • u₀ + b • w₀) hSmallNorm

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_splice_close_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_splice_close_chord

end -- original exposed noncomputable section of MovingNegativeDisplacement
end Original_MovingNegativeDisplacement

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks
   Source SHA256: edacf6f10c96702928fc3192dfdb42bf36fe14c636e52f935007c1cb7af1b348 -/
section Original_MovingNegativeClocks

/-! An end-fixing comparison clock for the actual negative variable-track
continuation preglue and its literal sewn square. The small physical splice
is read in the very same retained chord coordinates. The fixed labels are the original coefficient labels supplied by inclusion;
no analytic track, component, chord coordinate or physical map is changed.
No class or energy comparison is an input. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start
  lengthShift_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- The exact two-level clock of the original negative preglue. The original
shifted and unshifted portions have literal value identities; the in-splice
estimate is the checked displacement at the actual full matched chord. -/
theorem eventually_negativeMovingPreglue_close_literalSew
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
      dist ((negativeBreakingPreglue C w u R).comp (squareLengthReparam q))
        ((coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap (coefficientView hLower w)) < ε := by
  obtain ⟨Tₗ,hTₗ⟩ := ContinuationPreglueClass.compactSquare_pos_tail u.map middle.val u.atInput (half_pos hε)
  obtain ⟨Tᵣ,hTᵣ⟩ := ContinuationPreglueClass.compactSquare_neg_tail w.map middle.val w.atOutput (half_pos hε)
  let T := max 1 (max Tₗ (-Tᵣ))
  have hTl : Tₗ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTr : -T ≤ Tᵣ := by
    have hh : -Tᵣ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  filter_upwards [hAt, eventually_negativeMovingPreglue_splice_close_chord C w u hAt
    (ε / 2) (half_pos hε), eventually_ge_atTop (2 * (T+1))]
    with R hR hCenter hLong
  let U := negativeBreakingPreglue C w u R
  let l : C(CI,CI) := ⟨lengthShift (-R),
    continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(CI,CI) := ContinuousMap.id CI
  let a := stripParameter T
  let b := stripParameter (-T)
  let mid := stripParameter (-(R/2))
  have hla : l a = stripParameter (T-R) := by
    change lengthShift (-R) (stripParameter T) = _
    simp only [lengthShift_stripParameter, sub_eq_add_neg]
  have hlaMid : l a ≤ mid := by
    rw [hla]
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hmrb : mid ≤ r b := by
    change stripParameter (-(R/2)) ≤ stripParameter (-T)
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hLB (s : CI) (hs : s ≤ a) (t : CI) :
      dist (U (l s,t)) ((coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath s t) < ε := by
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (U (lengthShift (-R) chordStart,t)) (u.map (chordStart,t)) < ε
      rw [lengthShift_start, hR.atOutput, u.atOutput, dist_self]
      exact hε
    · exact ((stripParameter_val_mem_Ioo T).2.not_ge hs).elim
    · have hx : x ≤ T := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs
      change dist (U (lengthShift (-R) (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hc : stripParameter (x + -R) ≤ stripParameter (-(R/2)-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
      rw [hR.beyond_compact _ hc, compactStripShift_finite, neg_add_cancel_right, dist_self]
      exact hε
  have hRB (s : CI) (hs : b ≤ s) (t : CI) :
      dist (U (r s,t)) ((coefficientView hLower w).compactifiedPath s t) < ε := by
    change dist (U (s,t)) (w.map (s,t)) < ε
    have h₀ : stripParameter (-(R/2)+1) ≤ b :=
      ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
    rw [hR.central_compact _ (h₀.trans hs), dist_self]
    exact hε
  have hN (s : CI) (hs : s ∈ Icc (l a) (r b)) (t : CI) :
      dist (U (s,t)) (middle.val t) < ε/2 := by
    change s ∈ Icc (l a) b at hs
    rw [hla] at hs
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo (T-R)).1.not_ge hs.1).elim
    · exact ((stripParameter_val_mem_Ioo (-T)).2.not_ge hs.2).elim
    have hx₀ : T-R ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.1
    have hx₁ : x ≤ -T := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.2
    by_cases hL : x ≤ -(R/2)-1
    · have he : stripParameter x ≤ stripParameter (-(R/2)-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hL
      rw [hR.beyond_compact _ he, compactStripShift_finite]
      exact hTₗ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)) t
    by_cases hW : -(R/2)+1 ≤ x
    · have he : stripParameter (-(R/2)+1) ≤ stripParameter x :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hW
      rw [hR.central_compact _ he]
      exact hTᵣ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (hx₁.trans hTr)) t
    exact hCenter x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
  exact exists_squareLengthReparam_close_of_two_level_controls U
    (coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath (coefficientView hLower w).compactifiedPath l r
    (lengthShift_start _) rfl (stripParameter_val_mem_Ioo T).2
    (stripParameter_val_mem_Ioo (-T)).1 hlaMid hmrb hε hLB hRB hN
    (fun s hs t ↦ hTₗ s ((ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTl).trans hs) t)
    (fun s hs t ↦ hTᵣ s (hs.trans (ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTr)) t)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_close_literalSew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_close_literalSew

end -- original exposed noncomputable section of MovingNegativeClocks
end Original_MovingNegativeClocks

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass
   Source SHA256: ef315c47589a301d0b2d857c0000f558cbc6349b0656033de61f1064cd345a6c -/
section Original_MovingNegativeClass

/-! The original negative continuation preglue has the sum of the two
original coefficient classes, with its variable analytic lower track retained.
The existing same-chart compact-image theorem supplies one compact target set;
compact-controlled label retractions and the actual physical sewing clock
construct a homotopy relative to both complete chords. No class identity,
energy comparison, compact target, or replacement chart is assumed. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- Read the actual variable-track preglue in its original fixed
coefficient labels. The literal negative sewing class retains the full
original exterior chords and both original component maps. -/
theorem eventually_negativeMovingPreglue_signedClass_add
    (retr : SquareNeighborhoodRetracts M F Low L₁)
    (hClosed₀ : IsClosed Low) (hClosed₁ : IsClosed L₁)
    (hcol : NegativeExactCollar K lower (fun _ ↦ L₁) P L₀ L₁) :
    ∀ᶠ R : ℝ in atTop, ∀ g : NegativeBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low L₁) false true (negativeBreakingPreglue C w u R)
        (fun t ↦ hLower t (g.atLower t)) g.atUpper = (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
        (coefficientView hLower w).polygonClass := by
  obtain ⟨R₀,hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  have hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop R₀).mono fun R hR ↦ hR₀.at_length R hR
  let B := (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap (coefficientView hLower w)
  obtain ⟨Kimg,hKimg,hImg⟩ :=
    ContinuationBreakingFrames.exists_negative_compactImage C w u hcol
  let Kall := Kimg ∪ Set.range B
  have hKall : IsCompact Kall := hKimg.union (isCompact_range B.continuous)
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    hKall hClosed₀ hClosed₁
  filter_upwards [eventually_negativeMovingPreglue_close_literalSew C w u hEnd hLower hAt hε,
    hImg] with R hR hImage
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := negativeBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  have hA₀ (s : CI) : A (s,0) ∈ Low := hLower (q s) (g.atLower (q s))
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ Low :=
    (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_lower (coefficientView hLower w) s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ :=
    (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_upper (coefficientView hLower w) s
  have hAImage : Set.range A ⊆ Kall := by
    rintro z ⟨p,rfl⟩
    exact Or.inl (hImage (q p.1,p.2))
  have hBImage : Set.range B ⊆ Kall := subset_union_right
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B hAImage hBImage hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output.val t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels Low L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output.val input hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans ((coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_start (coefficientView hLower w) t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans ((coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_finish (coefficientView hLower w) t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    (fun t ↦ hLower t (g.atLower t)) g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
        (coefficientView hLower w).polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewClass_eq_add (coefficientView hLower w)
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_signedClass_add

end -- original exposed noncomputable section of MovingNegativeClass
end Original_MovingNegativeClass

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement
   Source SHA256: 2b14b4fdb6a5546cd34e8a3bf7d3b001f47f0125e1b919a81aa0794c38db3757 -/
section Original_MovingPositiveDisplacement

/-! Adapted from the verified fixed-label displacement proof; the lower analytic
track remains the original variable track. Uniform physical displacement of the literal positive splice from
the matched full chord in the retained chord-flow chart. Only the original
half-neck shifts, cutoff, and continuous ends are used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "CI" => ChordInterval

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)

/-- The exact positive splice tends uniformly to the full matched physical
chord, before any nonlinear correction or energy convergence. -/
theorem eventually_positiveMovingPreglue_splice_close_chord
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s - R / 2| < 1 → ∀ t : CI,
      dist (positiveBreakingPreglue C w u R (stripParameter s,t)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ := ContinuationPreglueClass.exists_negativeChordChart_small_displacement C hε
  have hHalf : Tendsto (fun R : ℝ ↦ R/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hSmall := hHalf.eventually
    (StripGluing.eventually_commonChart_neck C.chart.toOpenPartialHomeomorph
      C.center_mem C.center_zero (C.tendsto_straight_atTop w.map w.atInput)
      (C.tendsto_straight_atBot u.map u.atOutput) (half_pos hη))
  filter_upwards [hAt,hSmall] with R hR hBuffer s hs t
  let z : ℝ × ℝ := (s - R/2,t.val)
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by change -2 ≤ s - R/2; linarith,
      by change s - R/2 ≤ 2; linarith⟩, t.property⟩
  have h := hBuffer z hz
  have hW : z + (R/2,0) = (s,t.val) := by
    apply Prod.ext
    · change (s - R/2) + R/2 = s
      ring
    · simp [z]
  have hU : z - (R/2,0) = ((s,t.val) : ℝ × ℝ) - (R,0) := by
    apply Prod.ext
    · change (s - R/2) - R/2 = s - R
      ring
    · rfl
  rw [hW,hU] at h
  let w₀ := C.chart (C.straight w.map (s,t.val))
  let u₀ := C.chart (C.straight u.map (((s,t.val) : ℝ × ℝ) - (R,0)))
  let a := pregluingCutoff (s - R/2)
  let b := pregluingCutoff (-(s - R/2))
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  have hA : a ≤ 1 := pregluingCutoff_le_one _
  have hB : b ≤ 1 := pregluingCutoff_le_one _
  have hWg : ‖w₀‖ < η/2 := h.2.2.1
  have hUg : ‖u₀‖ < η/2 := h.2.2.2
  have hSmallNorm : ‖a • w₀ + b • u₀‖ < η := by
    calc
      ‖a • w₀ + b • u₀‖ ≤ ‖a • w₀‖ + ‖b • u₀‖ := norm_add_le _ _
      _ = a * ‖w₀‖ + b * ‖u₀‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ ‖w₀‖ + ‖u₀‖ := add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) hA) (mul_le_of_le_one_left (norm_nonneg _) hB)
      _ < η := by linarith only [hWg,hUg]
  have hForm : positiveBreakingPreglue C w u R (stripParameter s,t) =
      C.flow t.val (C.positiveSplice w.map u.map R (s,t.val)) := by
    simpa only [stripMap, projIcc_of_mem zero_le_one t.property,
      ChordFlowCoordinates.positiveFormula] using
      hR.formula (s,t.val) (show (s,t.val) ∈ Floer.closedStrip from t.property)
  rw [hForm, C.positiveSplice_window w.map u.map hs]
  exact hTube t (a • w₀ + b • u₀) hSmallNorm

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_splice_close_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_splice_close_chord

end -- original exposed noncomputable section of MovingPositiveDisplacement
end Original_MovingPositiveDisplacement

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks
   Source SHA256: 4ad71fd4ad57881ef821981362f2cdb9f012d88c69ea692c629dc072adc9e5b6 -/
section Original_MovingPositiveClocks

/-! An end-fixing comparison clock for the actual positive variable-track
continuation preglue and its literal sewn square. The small physical splice
is read in the very same retained chord coordinates. The fixed labels are the original coefficient labels supplied by inclusion;
no analytic track, component, chord coordinate or physical map is changed.
No class or energy comparison is an input. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- The exact clock of the original positive preglue: the unshifted
left part and restored right part keep their literal maps; the transition
is uniformly near the original full matching chord. -/
theorem eventually_positiveMovingPreglue_close_literalSew
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
      dist ((positiveBreakingPreglue C w u R).comp (squareLengthReparam q))
        ((coefficientView hLower w).sewMap (coefficientView (fun _ ↦ hEnd) u.toContinuation)) < ε := by
  obtain ⟨Tₗ,hTₗ⟩ := ContinuationPreglueClass.compactSquare_pos_tail w.map middle.val w.atInput (half_pos hε)
  obtain ⟨Tᵣ,hTᵣ⟩ := ContinuationPreglueClass.compactSquare_neg_tail u.map middle.val u.atOutput (half_pos hε)
  let T := max 1 (max Tₗ (-Tᵣ))
  have hTl : Tₗ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTr : -T ≤ Tᵣ := by
    have hh : -Tᵣ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  filter_upwards [hAt, eventually_positiveMovingPreglue_splice_close_chord C w u hAt
    (ε / 2) (half_pos hε), eventually_ge_atTop (2 * (T+1))]
    with R hR hCenter hLong
  let U := positiveBreakingPreglue C w u R
  let l : C(CI,CI) := ContinuousMap.id CI
  let r : C(CI,CI) := ⟨lengthShift R,
    continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let a := stripParameter T
  let b := stripParameter (-T)
  let mid := stripParameter (R/2)
  have hrb : r b = stripParameter (-T+R) := by
    change lengthShift R (stripParameter (-T)) = _
    rw [lengthShift_stripParameter]
  have hlaMid : l a ≤ mid := by
    change stripParameter T ≤ stripParameter (R/2)
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hmrb : mid ≤ r b := by
    rw [hrb]
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hLB (s : CI) (hs : s ≤ a) (t : CI) :
      dist (U (l s,t)) ((coefficientView hLower w).compactifiedPath s t) < ε := by
    change dist (U (s,t)) (w.map (s,t)) < ε
    have h₀ : a ≤ stripParameter (R/2-1) :=
      ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
    rw [hR.central_compact _ (hs.trans h₀), dist_self]
    exact hε
  have hRB (s : CI) (hs : b ≤ s) (t : CI) :
      dist (U (r s,t)) ((coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath s t) < ε := by
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo (-T)).1.not_ge hs).elim
    · change dist (U (lengthShift R chordFinish,t)) (u.map (chordFinish,t)) < ε
      rw [lengthShift_finish, hR.atInput, u.atInput, dist_self]
      exact hε
    · have hx : -T ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs
      change dist (U (lengthShift R (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hc : stripParameter (R/2+1) ≤ stripParameter (x+R) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
      rw [hR.beyond_compact _ hc, compactStripShift_finite, add_neg_cancel_right, dist_self]
      exact hε
  have hN (s : CI) (hs : s ∈ Icc (l a) (r b)) (t : CI) :
      dist (U (s,t)) (middle.val t) < ε/2 := by
    change s ∈ Icc a (r b) at hs
    rw [hrb] at hs
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo T).1.not_ge hs.1).elim
    · exact ((stripParameter_val_mem_Ioo (-T+R)).2.not_ge hs.2).elim
    have hx₀ : T ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.1
    have hx₁ : x ≤ -T+R := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.2
    by_cases hW : x ≤ R/2-1
    · have he : stripParameter x ≤ stripParameter (R/2-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hW
      rw [hR.central_compact _ he]
      exact hTₗ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (hTl.trans hx₀)) t
    by_cases hU : R/2+1 ≤ x
    · have he : stripParameter (R/2+1) ≤ stripParameter x :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hU
      rw [hR.beyond_compact _ he, compactStripShift_finite]
      exact hTᵣ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)) t
    exact hCenter x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
  exact exists_squareLengthReparam_close_of_two_level_controls U
    (coefficientView hLower w).compactifiedPath (coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath l r
    rfl (lengthShift_finish _) (stripParameter_val_mem_Ioo T).2
    (stripParameter_val_mem_Ioo (-T)).1 hlaMid hmrb hε hLB hRB hN
    (fun s hs t ↦ hTₗ s ((ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTl).trans hs) t)
    (fun s hs t ↦ hTᵣ s (hs.trans (ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTr)) t)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_close_literalSew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_close_literalSew

end -- original exposed noncomputable section of MovingPositiveClocks
end Original_MovingPositiveClocks

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass
   Source SHA256: ae0e93244863593a063096316c8da34aad67ba1c0b8287d5e3cccdae3bbeb568 -/
section Original_MovingPositiveClass

/-! The original positive continuation preglue has the sum of the two
original coefficient classes, with its variable analytic lower track retained.
The existing same-chart compact-image theorem supplies one compact target set;
compact-controlled label retractions and the actual physical sewing clock
construct a homotopy relative to both complete chords. No class identity,
energy comparison, compact target, or replacement chart is assumed. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- Read the actual compact preglue in its unchanged fixed pair. This is
the literal positive sewing class, not a proof about corrected strips or
a compactification. -/
theorem eventually_positiveMovingPreglue_signedClass_add
    (retr : SquareNeighborhoodRetracts M F Low L₁)
    (hClosed₀ : IsClosed Low) (hClosed₁ : IsClosed L₁)
    (hcol : PositiveExactCollar K lower (fun _ ↦ L₁) P L₀ L₁) :
    ∀ᶠ R : ℝ in atTop, ∀ g : PositiveBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low L₁) false true (positiveBreakingPreglue C w u R)
        (fun t ↦ hLower t (g.atLower t)) g.atUpper = (coefficientView hLower w).polygonClass +
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
  obtain ⟨R₀,hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  have hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop R₀).mono fun R hR ↦ hR₀.at_length R hR
  let B := (coefficientView hLower w).sewMap (coefficientView (fun _ ↦ hEnd) u.toContinuation)
  obtain ⟨Kimg,hKimg,hImg⟩ :=
    ContinuationBreakingFrames.exists_positive_compactImage C w u hcol
  let Kall := Kimg ∪ Set.range B
  have hKall : IsCompact Kall := hKimg.union (isCompact_range B.continuous)
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    hKall hClosed₀ hClosed₁
  filter_upwards [eventually_positiveMovingPreglue_close_literalSew C w u hEnd hLower hAt hε,
    hImg] with R hR hImage
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := positiveBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  have hA₀ (s : CI) : A (s,0) ∈ Low := hLower (q s) (g.atLower (q s))
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ Low :=
    (coefficientView hLower w).sewMap_lower (coefficientView (fun _ ↦ hEnd) u.toContinuation) s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ :=
    (coefficientView hLower w).sewMap_upper (coefficientView (fun _ ↦ hEnd) u.toContinuation) s
  have hAImage : Set.range A ⊆ Kall := by
    rintro z ⟨p,rfl⟩
    exact Or.inl (hImage (q p.1,p.2))
  have hBImage : Set.range B ⊆ Kall := subset_union_right
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B hAImage hBImage hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input.val t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels Low L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output input.val hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans ((coefficientView hLower w).sewMap_start (coefficientView (fun _ ↦ hEnd) u.toContinuation) t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans ((coefficientView hLower w).sewMap_finish (coefficientView (fun _ ↦ hEnd) u.toContinuation) t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    (fun t ↦ hLower t (g.atLower t)) g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      (coefficientView hLower w).polygonClass +
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact (coefficientView hLower w).sewClass_eq_add (coefficientView (fun _ ↦ hEnd) u.toContinuation)
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_signedClass_add

end -- original exposed noncomputable section of MovingPositiveClass
end Original_MovingPositiveClass

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional
   Source SHA256: d868391c244474f1bf852e168d4baccc2adf8c437b88ff26d15b162f09003a1a -/
section Original_MovingRegional

/-!
# Original moving regional classes

The labelled homotopy of the actual preglue is composed with the radial
path in the supplied, unchanged weighted tube. A single tail per matched
breaking works for every regional state. Analytic lower tracks remain the
original ones, and their fixed coefficient-label inclusion is read only
when forming the signed class. Neither zeros nor decay estimates are
needed for this stronger regional statement.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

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
  {L₀ L₁ Low : Set M} {lower : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The negative whole-region class formula in the original coefficient
labels. The tail precedes all regional correction states. -/
def NegativeMovingClassAddition
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels Low L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
          (coefficientView hLo w).polygonClass

/-- The positive whole-region formula preserves the positive order of
the two original components and their full matched chord. -/
def PositiveMovingClassAddition
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
    ∀ (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region),
    signedSquareClass (stripLabels Low L₁) false true ((T.frames R hR).tube.map b)
      (fun s ↦ hLo s ((T.full_boundary R hR hb s).1))
      (fun s ↦ (T.full_boundary R hR hb s).2) =
        (coefficientView hLo w).polygonClass +
          (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass

/-- Same-chart preglue sewing and the literal radial homotopy establish
negative class addition on the full original tube region. -/
theorem negativeMovingClassAddition [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A Low L₁)
    (hc₀ : IsClosed Low) (hc₁ : IsClosed L₁)
    (hcol : NegativeExactCollar K lower (fun _ ↦ L₁) P L₀ L₁)
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) :
    NegativeMovingClassAddition T hEnd hLo := by
  filter_upwards [eventually_negativeMovingPreglue_signedClass_add
    C w u hEnd hLo retr hc₀ hc₁ hcol] with R hClass
  intro hR b hb
  exact (negative_regional_signedClass_eq_preglue T R hR hLo
    (fun _ ↦ Subset.rfl) hb).trans (hClass (T.preglue_at.at_length R hR))

/-- The same construction for the positive original breaking family. -/
theorem positiveMovingClassAddition [ProperSpace V]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (retr : SquareNeighborhoodRetracts M A Low L₁)
    (hc₀ : IsClosed Low) (hc₁ : IsClosed L₁)
    (hcol : PositiveExactCollar K lower (fun _ ↦ L₁) P L₀ L₁)
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hEnd : L₀ ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) :
    PositiveMovingClassAddition T hEnd hLo := by
  filter_upwards [eventually_positiveMovingPreglue_signedClass_add
    C w u hEnd hLo retr hc₀ hc₁ hcol] with R hClass
  intro hR b hb
  exact (positive_regional_signedClass_eq_preglue T R hR hLo
    (fun _ ↦ Subset.rfl) hb).trans (hClass (T.preglue_at.at_length R hR))

/-- Read the whole-region result on any native recovery of precisely
that supplied state; only the original coefficient inclusion is applied. -/
theorem NegativeMovingClassAddition.native_class_add
    {w : ContinuationStrip K lower (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    {T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u}
    {hEnd : L₀ ⊆ Low} {hLo : ∀ s, lower s ⊆ Low}
    (h : NegativeMovingClassAddition T hEnd hLo) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ L₁) input y.val,
        g.map = (T.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
              (coefficientView hLo w).polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  apply (coefficientView_class_readback hLo g).trans
  simpa only [← hg] using he

/-- Positive native recoveries retain their original complete endpoints
and variable lower track when their coefficient class is read. -/
theorem PositiveMovingClassAddition.native_class_add
    {w : ContinuationStrip K lower (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    {T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u}
    {hEnd : L₀ ⊆ Low} {hLo : ∀ s, lower s ⊆ Low}
    (h : PositiveMovingClassAddition T hEnd hLo) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : T.start ≤ R,
      ∀ (b : StripW1p δ (T.frames R hR).planes 4), b ∈ (T.frames R hR).tube.region →
      ∀ g : ContinuationStrip K lower (fun _ ↦ L₁) y.val output,
        g.map = (T.frames R hR).tube.map b →
          (coefficientView hLo g).polygonClass =
            (coefficientView hLo w).polygonClass +
              (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
  filter_upwards [h] with R hR
  intro hr b hb g hg
  have he := hR hr b hb
  apply (coefficientView_class_readback hLo g).trans
  simpa only [← hg] using he

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingRegional
end Original_MovingRegional

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled
   Source SHA256: d2105b28f3816164cfca4ce9efbb2fea47b81244ac1985f6bcbec0d978532b68 -/
section Original_MovingInstalled

/-! Addition commutes with the exact existing presentation transport from
the native coefficient supports to the installed common labels. This changes
neither a physical square nor its side orientation, and is used only after
the actual geometric class comparison has been established. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The canonical equality transport of the original label presentations
is additive. No change of geometric class or representative is involved. -/
theorem polygonClass_labelCast_add {M O : Type} [TopologicalSpace M]
    {L L' : O → Set M} (h : L = L') (x y : PolygonClass (TopCat.of M) L) :
    cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) (x + y) =
      cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) x +
      cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) y := by
  cases h
  rfl

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)] (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support
  (CylindricalGraphBraneAttachment.upperBrane edge hr s)

/-- A proved class sum in the actual native coefficient supports is the
same sum in the original installed common-label module. The three datums
and all six complete endpoint paths can be different. -/
theorem installedMovingCoefficientClass_add_of_original_add
    {A B C : ContinuationData Form}
    {i₁ o₁ i₂ o₂ i₃ o₃ : C(ChordInterval,Target)}
    (v : ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i₁ o₁)
    (u : ContinuationStrip B (fun _ ↦ Low) (fun _ ↦ High) i₂ o₂)
    (w : ContinuationStrip C (fun _ ↦ Low) (fun _ ↦ High) i₃ o₃)
    (h : v.polygonClass = u.polygonClass + w.polygonClass) :
    installedMovingCoefficientClass G edge hRef upper hUpper hr s a v =
      installedMovingCoefficientClass G edge hRef upper hUpper hr s a u +
        installedMovingCoefficientClass G edge hRef upper hUpper hr s a w := by
  unfold installedMovingCoefficientClass
  rw [h]
  exact polygonClass_labelCast_add
    (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hr s).symm
    u.polygonClass w.polygonClass

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingInstalled
end Original_MovingInstalled

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts
   Source SHA256: cd4ae9b48c6271e18287014cc6e6518f2678f207a46f7b2239eb788ebda5cdda -/
section Original_MovingRetracts

/-!
# Neighborhood retractions for the original moving coefficient labels

The lower coefficient label already forgets only the planar profile. Its
embedding is the full plane times the original time-one moved vertex brane,
regrouped in the same edge-first target. The upper label is exactly the
original trace brane. Tubular retractions for these actual embeddings provide
the compact-controlled homotopy used in the moving preglue class comparison.
The analytic lower track, equation and native map are unchanged.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IR" => sphereProductModel RD
local notation "IA" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) IP) IR)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "LinearAmbient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))

/-- The actual planar-free product of the original moved vertex embedding.
It is the preexisting lower coefficient support, not an analytic replacement
for the prescribed moving Lagrangian track. -/
def movingCoefficientEmbedding (P : StripData (sphereProductForm (Dart E))) :
    SmoothEmbedding (𝓘(ℝ, ℂ).prod IV) IA ∞ (ℂ × (V → TrineLevel)) Target := by
  let e := (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)).prodMap
    (movedLowerEmbedding G φ edge P)
  let a := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) IP IR
    ℂ (UnitSphere × UnitSphere) (RD → UnitSphere) ∞).symm
  exact SmoothEmbedding.ofIsSmoothEmbedding (a ∘ e)
    (a.isSmoothEmbedding_comp (by simp) e.isSmoothEmbedding)

@[simp] theorem movingCoefficientEmbedding_apply
    (P : StripData (sphereProductForm (Dart E))) (p : ℂ × (V → TrineLevel)) :
    movingCoefficientEmbedding G φ edge P p =
      ((p.1, (movedLowerParam G φ edge P p.2).1),
        (movedLowerParam G φ edge P p.2).2) := by
  simp [movingCoefficientEmbedding]

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)

local notation "P" => Pairwise.NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a (∅, false)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a

/-- Exact range in the unchanged common coefficient label. -/
theorem movingCoefficientEmbedding_range :
    range (movingCoefficientEmbedding G φ edge P) = Low := by
  have hRange := movedLowerParam_range G φ edge P
  apply Set.ext
  intro z
  constructor
  · rintro ⟨p,rfl⟩
    rw [movingCoefficientEmbedding_apply]
    change (movedLowerParam G φ edge P p.2) ∈
      compactSupport edge (originalMovedLower G hRef upper hUpper a)
    exact hRange ▸ mem_range_self p.2
  · intro hz
    have hz' : (z.1.2,z.2) ∈
        compactSupport edge (chordFinalLower P G.vertexConstraint) := hz
    rw [← hRange] at hz'
    obtain ⟨p,hp⟩ := hz'
    refine ⟨(z.1.1,p), ?_⟩
    rw [movingCoefficientEmbedding_apply, hp]

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- Closedness of the same original upper coefficient support follows
from properness of its existing complete trace embedding. -/
theorem isClosed_movingCoefficientUpper : IsClosed High := by
  exact (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range

include φ in
/-- All three neighborhood retractions are constructed from the literal
embeddings. Actual points on the two labels discharge nonemptiness; the
statement does not assume target compactness, Lagrangian geometry of the
coefficient enlargement, or a class-preserving homotopy. -/
theorem nonempty_movingCoefficientRetracts (x₀ : Low) (x₁ : High) :
    Nonempty (SquareNeighborhoodRetracts Target LinearAmbient Low High) := by
  let L := movingCoefficientEmbedding G φ edge P
  let U := (upperBrane edge hR s).embedding
  have hL : range L = Low := movingCoefficientEmbedding_range G φ edge hRef upper hUpper a
  have hU : range U = High := rfl
  have hx₀ : x₀.val ∈ range L := by simpa only [hL] using x₀.property
  have hx₁ : x₁.val ∈ range U := by simpa only [hU] using x₁.property
  obtain ⟨p,hp⟩ := hx₀
  obtain ⟨q,hq⟩ := hx₁
  letI : Nonempty (ℂ × (V → TrineLevel)) := ⟨p⟩
  letI : Nonempty (upperBrane edge hR s).carrier := ⟨q⟩
  letI : Nonempty Target := ⟨x₀.val⟩
  letI := upperBrane_isManifold edge hR s
  haveI : (upperBrane edge hR s).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod
      (nativeStageModel (remainingActive edge s))).Boundaryless
  obtain ⟨retr,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion RD) L U
  rw [← hL, ← hU]
  exact ⟨retr⟩

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingRetracts
end Original_MovingRetracts

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue
   Source SHA256: 9516c483332c1c7420a0de2e4cd314317b6e8d5db3fb9c65460303c73c46130a -/
section Original_MovingPreglue

/-!
# Original moving continuation preglue class addition

Both breaking signs and both selected moving directions use the same
physical preglue and its original chord-flow coordinates. The actual lower
track and endpoint graph are included in the already installed lower
coefficient cylinder. Its retractions and the original upper retractions
are constructed, and the selected family's exact collars supply the
geometric hypotheses. Nothing about the desired class identity is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "CI" => ChordInterval
local notation "Target" => Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hr s)
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward

variable {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  (K : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

/-- The actual negative preglue's coefficient class is the sum of its
autonomous end class and its unchanged moving continuation class. This
holds for every original selected member, direction and full chord pair. -/
theorem eventually_selectedMoving_negativePreglue_class_add
    {input : C(CI,Target)} {middle output : HamiltonianChord A (Track chordStart) High}
    (C : ChordFlowCoordinates A (Track chordStart) High middle.val X)
    (w : ContinuationStrip (K.family.data c) Track (fun _ ↦ High) input middle.val)
    (u : Strip A middle output) :
    ∀ᶠ R : ℝ in atTop, ∀ g : NegativeBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low High) false true (negativeBreakingPreglue C w u R)
        (fun t ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward t (g.atLower t)) g.atUpper =
        (coefficientView (fun _ ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward chordStart) u.toContinuation).polygonClass +
        (movingStripCoefficientView G edge hRef upper hUpper hr W s a forward w).polygonClass := by
  let hLow := selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward
  obtain ⟨retr⟩ := nonempty_movingCoefficientRetracts G φ edge hRef upper hUpper a hr s
    ⟨w.map (0,0), hLow 0 (w.atLower 0)⟩ ⟨w.map (0,1), w.atUpper 0⟩
  exact eventually_negativeMovingPreglue_signedClass_add C w u (hLow chordStart) hLow retr
    (isClosed_movingCoefficientLower G edge hRef upper hUpper a)
    (isClosed_movingCoefficientUpper edge hr s)
    (movingNegativeExactCollar G φ edge hr hRef upper hUpper W a
      (K.family.exact_negative c) forward s K.lower_negative_collar)

/-- The actual positive preglue has the same original coefficient-class
sum in its positive order. The original upper support and both full
endpoint paths are retained. -/
theorem eventually_selectedMoving_positivePreglue_class_add
    {output : C(CI,Target)} {middle input : HamiltonianChord A (Track chordFinish) High}
    (C : ChordFlowCoordinates A (Track chordFinish) High middle.val X)
    (w : ContinuationStrip (K.family.data c) Track (fun _ ↦ High) middle.val output)
    (u : Strip A input middle) :
    ∀ᶠ R : ℝ in atTop, ∀ g : PositiveBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low High) false true (positiveBreakingPreglue C w u R)
        (fun t ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward t (g.atLower t)) g.atUpper =
        (movingStripCoefficientView G edge hRef upper hUpper hr W s a forward w).polygonClass +
        (coefficientView (fun _ ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward chordFinish) u.toContinuation).polygonClass := by
  let hLow := selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward
  obtain ⟨retr⟩ := nonempty_movingCoefficientRetracts G φ edge hRef upper hUpper a hr s
    ⟨w.map (0,0), hLow 0 (w.atLower 0)⟩ ⟨w.map (0,1), w.atUpper 0⟩
  exact eventually_positiveMovingPreglue_signedClass_add C w u (hLow chordFinish) hLow retr
    (isClosed_movingCoefficientLower G edge hRef upper hUpper a)
    (isClosed_movingCoefficientUpper edge hr s)
    (movingPositiveExactCollar G φ edge hr hRef upper hUpper W a
      (K.family.exact_positive c) forward s K.lower_positive_collar)

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingPreglue
end Original_MovingPreglue

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication
   Source SHA256: 7a9bfe72c955b9d084b0803434f59c598a863e343c35ae1548e239b1fd65f6bc -/
section Original_MovingApplication

/-!
# Every original selected moving breaking has regional class addition

The property below refers to the supplied retained moving frame family.
It keeps all chosen coordinate maps and readouts, including arbitrary
admissible per-neck choices. Its actual selected-family theorem constructs
the class comparison for every matched breaking and every regional state,
in both signs and every moving direction, before the coherent zeros are
specialized. No inverse, smallness estimate or second family is selected.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 190000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "CI" => ChordInterval

section Retained

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MFibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => Point × (ℝ × MBase)
local notation "MJet" => MFeature × (Point →L[ℝ] MFeature)

local instance movingBaseNormedGroup : NormedAddCommGroup MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingBaseNormedSpace : NormedSpace ℝ MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance movingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace
local instance movingJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {High Low Lm Lp : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord Pm Lm High, ChordFlowCoordinates Pm Lm High x.val Xm}
  {Cp : ∀ x : HamiltonianChord Pp Lp High, ChordFlowCoordinates Pp Lp High x.val Xp}

/-- The original supplied retained moving family has class addition for
every matched pair, in both signs, with the original coefficient labels. -/
def MovingClassAddition
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low) : Prop :=
  (∀ (input : C(CI,Target)) (x y : HamiltonianChord Pm Lm High)
    (w : ContinuationStrip K lower (fun _ ↦ High) input x.val) (u : Strip Pm x y),
    NegativeMovingClassAddition (T.negative input x y w u).toNegativeBreakingFrames hLm hLo) ∧
  (∀ (output : C(CI,Target)) (x y : HamiltonianChord Pp Lp High)
    (w : ContinuationStrip K lower (fun _ ↦ High) x.val output) (u : Strip Pp y x),
    PositiveMovingClassAddition (T.positive output x y w u).toPositiveBreakingFrames hLp hLo)

end Retained

section Selected

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "D" => RemainingDart edge
local notation "Target" => Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm D
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support
  (CylindricalGraphBraneAttachment.upperBrane edge hr s)
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward
local notation "hLow" => selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MFibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => Point × (ℝ × MBase)
local notation "MJet" => MFeature × (Point →L[ℝ] MFeature)

local instance selectedMovingBaseNormedGroup : NormedAddCommGroup MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance selectedMovingBaseNormedSpace : NormedSpace ℝ MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance selectedMovingFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance selectedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance selectedMovingJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace
local instance selectedMovingJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

variable {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {δ : ℝ} {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel (RemainingDart edge))) (Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge)}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm] [ProperSpace Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp] [ProperSpace Xp]
  {Cm : ∀ x : HamiltonianChord A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordStart) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)),
    ChordFlowCoordinates A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordStart) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)) x.val Xm}
  {Cp : ∀ x : HamiltonianChord A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordFinish) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)),
    ChordFlowCoordinates A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordFinish) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)) x.val Xp}

/-- Every originally selected moving comparison has class addition on
the full regions of exactly the supplied retained frames. The original
member, lower track, upper support, weight, coordinates and all full
chords are unchanged; both breaking signs and every direction are covered. -/
theorem selectedMovingClassAddition
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp) :
    MovingClassAddition T (hLow chordStart) (hLow chordFinish) hLow := by
  constructor
  · intro input x y w u
    filter_upwards [eventually_selectedMoving_negativePreglue_class_add G φ edge hRef upper hUpper
      hr W a s forward Kf c (Cm x) w u] with R hClass
    intro hR b hb
    exact (negative_regional_signedClass_eq_preglue
      (T.negative input x y w u).toNegativeBreakingFrames R hR hLow
      (fun _ ↦ Subset.rfl) hb).trans
      (hClass ((T.negative input x y w u).preglue_at.at_length R hR))
  · intro output x y w u
    filter_upwards [eventually_selectedMoving_positivePreglue_class_add G φ edge hRef upper hUpper
      hr W a s forward Kf c (Cp x) w u] with R hClass
    intro hR b hb
    exact (positive_regional_signedClass_eq_preglue
      (T.positive output x y w u).toPositiveBreakingFrames R hR hLow
      (fun _ ↦ Subset.rfl) hb).trans
      (hClass ((T.positive output x y w u).preglue_at.at_length R hR))

end Selected

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingApplication
end Original_MovingApplication

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.Choices
   Source SHA256: aff3a1accaee9aad9ffa2328ed9abbcd479e18b0e5e8cbe1d3da1c900b0ab3cf -/
section Original_Choices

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

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise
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

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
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

attribute [local instance] movingBaseNormedGroup movingBaseNormedSpace
  movingFeatureNormedSpace movingFeatureDerivativeNormedSpace
  movingJetNormedSpace movingJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {High Low Lm Lp : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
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

end -- original exposed noncomputable section of Choices
end Original_Choices

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.Paper
   Source SHA256: a386d35c30348280f0cfd815f88ccd2cbe20aafd82210465c8f18558522543f0 -/
section Original_Paper

/-!
# Labelled class addition for all nine original continuation problems

This dispatch retains the caller's exact frame families, original datum,
full endpoint paths, positive weight, moving tracks and correction states.
The theorem proves the stronger regional class identity; recovery adds the
native-strip reading without selecting a new map. Physical jet, inverse,
phase, or norm-decay hypotheses are unnecessary for this topological step.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationJets
  ContinuationData ContinuationWeight OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  CylindricalEndData CylindricalEndData.Boundary CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker (OriginalPacketCylindricalWeight)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters
local notation "Physical" => originalHeightData hRef Up hUp a

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

def PaperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedMoving _ _ _ _ forward _ => fun T ↦ ∀ c,
      MovingClassAddition (T c)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward chordStart)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward chordFinish)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward)

/-- All actual label geometry is discharged for the original nine paper
constructors and every stored member. The original supplied frames and
weight are unchanged, and the tails work for every regional state. -/
theorem paperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperClassAddition hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (stageNondegenerateEnd G φ Pm s rfl)
        (isClosed_vertexConstraint G) (paper_stage_isClosed s) (T b)
  | compactPhysical i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | compactFinal i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (finalNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (paper_final_lower_isClosed G (Physical i))
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data pm i) i (hQ pm i).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ selectedMovingClassAddition G φ edge hRef Up hUp hR WB a s forward Kf c (T c)

/-- The named original retained choice is a specialization. The principal
statement above also accepts the exact family refined by the coherent
correction producer and does not make a second frame selection. -/
theorem retainedPaperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperClassAddition hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperClassAddition hQ W ordinaryAxes F aL problem _

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of Paper
end Original_Paper

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled
   Source SHA256: f67711e46e5c1c43dfacabe401a9df55e5393bbd83746a668080b477c6d77f09 -/
section Original_MovingChoicesInstalled

/-!
# Original moving breaking classes in the installed coefficient module

For the same selected moving family and the same admitted neck, transport
the proved native coefficient class to its exact existing common-label
presentation. The recovery, correction state, frame, original components
and complete endpoint paths are unchanged. This adapter does not increase
the neck or select another class or representative.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] movingFramesFeatureBaseNormedGroup movingFramesFeatureBaseNormedSpace
  movingFramesFeatureNormedSpace movingFramesFeatureDerivativeNormedSpace
  movingFramesJetNormedSpace movingFramesJetProper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "CI" => ChordInterval
local notation "Target" => Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support
  (CylindricalGraphBraneAttachment.upperBrane edge hr s)
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward
local notation "hLow" => selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward

variable {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {δ : ℝ} {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel (RemainingDart edge))) (Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge)}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordStart) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)),
    ChordFlowCoordinates A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordStart) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)) x.val Xm}
  {Cp : ∀ x : HamiltonianChord A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordFinish) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)),
    ChordFlowCoordinates A ((NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper W a forward) chordFinish) (JainFirst.NativeInterface.V2.BraneData.support (CylindricalGraphBraneAttachment.upperBrane edge hr s)) x.val Xp}

/-- The literal native recovery and its original matched pair have the
class sum in the already installed common-label module at this same neck.
The original admission proof is part of the assertion. -/
def SelectedMovingInstalledBreakingClassAt
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp) :
    MovingBreakingChoice T → ℝ → Prop
  | Sum.inl q, R =>
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip (Kf.family.data c) Track (fun _ ↦ High) q.input q.output.val,
        g.map = (t.frames R hR).tube.map b →
          installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow g) =
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView (fun _ ↦ hLow chordStart) q.autonomous.toContinuation) +
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow q.continuation)
  | Sum.inr q, R =>
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ g : ContinuationStrip (Kf.family.data c) Track (fun _ ↦ High) q.input.val q.output,
        g.map = (t.frames R hR).tube.map b →
          installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow g) =
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView hLow q.continuation) +
            installedMovingCoefficientClass G edge hRef upper hUpper hr s a
              (coefficientView (fun _ ↦ hLow chordFinish) q.autonomous.toContinuation)

/-- Exact label-presentation transport preserves the original admitted
neck, component order and complete paths. No new tail is selected. -/
theorem selectedMovingInstalledBreakingClassAt
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp)
    (q : MovingBreakingChoice T) (R : ℝ)
    (h : MovingBreakingClassAt T (hLow chordStart) (hLow chordFinish) hLow q R) :
    SelectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R := by
  cases q with
  | inl q =>
    obtain ⟨hR, hClass⟩ := h
    refine ⟨hR, ?_⟩
    intro b hb g hg
    exact installedMovingCoefficientClass_add_of_original_add G edge hRef upper hUpper hr s a
      (coefficientView hLow g)
      (coefficientView (fun _ ↦ hLow chordStart) q.autonomous.toContinuation)
      (coefficientView hLow q.continuation) (hClass b hb g hg)
  | inr q =>
    obtain ⟨hR, hClass⟩ := h
    refine ⟨hR, ?_⟩
    intro b hb g hg
    exact installedMovingCoefficientClass_add_of_original_add G edge hRef upper hUpper hr s a
      (coefficientView hLow g) (coefficientView hLow q.continuation)
      (coefficientView (fun _ ↦ hLow chordFinish) q.autonomous.toContinuation)
      (hClass b hb g hg)

/-- The established selected moving class addition supplies an installed
class tail for every original chosen breaking, with no class premise. -/
theorem selectedMovingInstalledChoice_tail [ProperSpace Xm] [ProperSpace Xp]
    (T : RetainedMovingBreakingFrames W forward (Kf.family.data c) Track (fun _ ↦ High)
      lowerBrane upperBrane δ A A (Track chordStart) High (Track chordFinish) High Cm Cp)
    (q : MovingBreakingChoice T) :
    ∀ᶠ R : ℝ in atTop,
      SelectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R := by
  filter_upwards [(selectedMovingClassAddition G φ edge hRef upper hUpper hr W a s forward Kf c T).choice_tail q]
    with R hR
  exact selectedMovingInstalledBreakingClassAt G φ edge hRef upper hUpper hr W a s forward Kf c T q R hR

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of MovingChoicesInstalled
end Original_MovingChoicesInstalled

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck
   Source SHA256: e524babb83d8a625f827518e4956501b6c09011a56ab63d8a6a89bc17c3699b9 -/
section Original_CommonNeck

/-!
# One later neck for the original finite continuation breaking carriers

The index type below may be the disjoint union of the finite allowed
carriers of every required continuation problem. Each entry stores its
original problem, member, matched pair and retained frame family. The
class theorem is proved before any correction is chosen, so it applies
to the same coherent phase-sliced correction without changing its state,
equation, endpoints, inverse, constants or weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationJets
  ContinuationData ContinuationWeight OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  CylindricalEndData CylindricalEndData.Boundary CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker (OriginalPacketCylindricalWeight)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- An original member and matched breaking of one of the nine original
paper problems. This is data only: there is no target class assumption. -/
def PaperBreakingChoice (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Type :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .compactPhysical _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .compactFinal _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ Σ c : Λ, MovingBreakingChoice (T c)

/-- At an admitted neck every regional correction of this exact original
breaking has the component sum when read as the same native strip.
For moving tracks, the exact installed coefficient labels and original
analytic map are both retained. -/
def PaperBreakingClassAt (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) →
      PaperBreakingChoice hQ W ordinaryAxes F aL δ problem T → ℝ → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .compactPhysical _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .compactFinal _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .ordinaryToIncoming _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .incomingToOrdinary _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedCompact _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedIncomingToOrdinary _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedMoving s _ _ _ forward Kf => fun T q neck ↦
      SelectedMovingInstalledBreakingClassAt G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) a s forward Kf q.1 (T q.1) q.2 neck

/-- The actual geometry theorem supplies the eventual class identity of
each original breaking. No class identity is assumed by this consumer. -/
theorem paperBreakingChoice_tail (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (q : PaperBreakingChoice hQ W ordinaryAxes F aL δ problem T) :
    ∀ᶠ neck : ℝ in atTop, PaperBreakingClassAt hQ W ordinaryAxes F aL δ problem T q neck := by
  have hClass := paperClassAddition hQ W ordinaryAxes F aL problem T
  cases problem with
  | ordinary Pm Pp s Kf => exact (hClass q.1).choice_tail q.2
  | compactPhysical i Kf => exact (hClass q.1).choice_tail q.2
  | compactFinal i Kf => exact (hClass q.1).choice_tail q.2
  | ordinaryToIncoming P s Kf => exact (hClass q.1).choice_tail q.2
  | incomingToOrdinary P s Kf => exact (hClass q.1).choice_tail q.2
  | selectedCompact pm pp i Kf => exact (hClass q.1).choice_tail q.2
  | ordinaryToSelectedIncoming P s p Kf => exact (hClass q.1).choice_tail q.2
  | selectedIncomingToOrdinary P s p Kf => exact (hClass q.1).choice_tail q.2
  | selectedMoving s he p b forward Kf =>
      exact selectedMovingInstalledChoice_tail G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) a s forward Kf q.1 (T q.1) q.2

/-- One common later neck for all the original finite allowed carriers
at once. The caller supplies the original data and exact retained frames.
Only the lower neck bound changes; all regional states are still quantified
universally, so the chosen coherent corrections are preserved literally. -/
theorem finite_paper_breakings_common_neck (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    {ι : Type} [Finite ι]
    (problem : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (T : ∀ i, RetainedPaperFrames hQ W ordinaryAxes F aL δ (problem i))
    (q : ∀ i, PaperBreakingChoice hQ W ordinaryAxes F aL δ (problem i) (T i))
    (N : ℝ) :
    ∃ M : ℝ, N ≤ M ∧ ∀ neck : ℝ, M ≤ neck →
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i) (T i) (q i) neck := by
  have hAll : ∀ᶠ neck : ℝ in atTop,
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i) (T i) (q i) neck :=
    eventually_all.2 fun i ↦
      paperBreakingChoice_tail hQ W ordinaryAxes F aL (problem i) (T i) (q i)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hAll
  exact ⟨max N N₀, le_max_left _ _, fun neck hneck ↦
    hN₀ neck ((le_max_right N N₀).trans hneck)⟩

/-- The same common-neck theorem for the canonical retained family. The
principal theorem above permits the exact family refined by the coherent
correction producer, with no second choice of analytical data. -/
theorem retained_finite_paper_breakings_common_neck
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    {ι : Type} [Finite ι]
    (problem : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (q : ∀ i, PaperBreakingChoice hQ W ordinaryAxes F aL δ (problem i)
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le (problem i)))
    (N : ℝ) :
    ∃ M : ℝ, N ≤ M ∧ ∀ neck : ℝ, M ≤ neck →
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i)
        (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le (problem i)) (q i) neck :=
  finite_paper_breakings_common_neck hQ W ordinaryAxes F aL problem _ q N

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of CommonNeck
end Original_CommonNeck

/- Original module: JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery
   Source SHA256: 58623686bc548ee15150a0c8cb24efdfb764fcb2199d02279fa8a7a3648f3fae -/
section Original_NativeRecovery

/-!
# The same literal native recovery at the common admitted neck

These consumers instantiate the already established original class predicate
with the native strip from the smooth-recovery, pointwise-equation and
finite-energy predecessors, all on the same literal tube map. They preserve
the original state and admission proof and make no new correction choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationMovingCoefficientLabels
  ContinuationJets ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Equation

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The original pointwise equation of the literal recovered map, with
its original continuation datum. This is precisely the equation accepted
by the existing nativeRecovery constructor. -/
def RecoveryEquation (K : ContinuationData form)
    (g : C(ChordInterval × ChordInterval, M)) : Prop :=
  ∀ z ∈ openStrip,
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap g) z (1, 0) +
      K.complexStructure.tangentEndomorphism (z, stripMap g z)
        (continuationTimeDerivative K g z) = 0

end Equation

section Compact

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "CompactModel" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

attribute [local instance] compactFramesJetProper

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}

/-- The exact negative coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem CompactBreakingClassAt.negative_nativeRecovery
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (q : NegativeBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pm L₀ L₁) (R : ℝ)
    (h : CompactBreakingClassAt T (Sum.inl q) R) :
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := CompactModel) (fun _ ↦ L₀) (fun _ ↦ L₁)
          q.input q.output.val ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (nativeRecovery (D := K) (g := (t.frames R hR).tube.map b)
          hRecovery hEquation hEnergy).polygonClass =
          q.autonomous.toContinuation.polygonClass + q.continuation.polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery (D := K)
    (g := ((T.negative q.input q.middle q.output q.continuation q.autonomous).frames R hR).tube.map b)
    hRecovery hEquation hEnergy) rfl

/-- The exact positive coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem CompactBreakingClassAt.positive_nativeRecovery
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (q : PositiveBreakingChoice K (fun _ ↦ L₀) (fun _ ↦ L₁) Pp L₀ L₁) (R : ℝ)
    (h : CompactBreakingClassAt T (Sum.inr q) R) :
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := CompactModel) (fun _ ↦ L₀) (fun _ ↦ L₁)
          q.input.val q.output ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (nativeRecovery (D := K) (g := (t.frames R hR).tube.map b)
          hRecovery hEquation hEnergy).polygonClass =
          q.continuation.polygonClass + q.autonomous.toContinuation.polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery (D := K)
    (g := ((T.positive q.output q.middle q.input q.continuation q.autonomous).frames R hR).tube.map b)
    hRecovery hEquation hEnergy) rfl

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] movingBaseNormedGroup movingBaseNormedSpace
  movingFeatureNormedSpace movingFeatureDerivativeNormedSpace
  movingJetNormedSpace movingJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {High Low Lm Lp : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {Xm Xp : Type} [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
  [NormedAddCommGroup Xp] [NormedSpace ℝ Xp]
  {Cm : ∀ x : HamiltonianChord Pm Lm High, ChordFlowCoordinates Pm Lm High x.val Xm}
  {Cp : ∀ x : HamiltonianChord Pp Lp High, ChordFlowCoordinates Pp Lp High x.val Xp}

/-- The exact negative coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem MovingBreakingClassAt.negative_nativeRecovery
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low)
    (q : NegativeBreakingChoice K lower (fun _ ↦ High) Pm Lm High) (R : ℝ)
    (h : MovingBreakingClassAt T hLm hLp hLo (Sum.inl q) R) :
    let t := T.negative q.input q.middle q.output q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := IM) lower (fun _ ↦ High)
          q.input q.output.val ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (coefficientView hLo (nativeRecovery (D := K) (g := (t.frames R hR).tube.map b)
          hRecovery hEquation hEnergy)).polygonClass =
          (coefficientView (fun _ ↦ hLm) q.autonomous.toContinuation).polygonClass +
          (coefficientView hLo q.continuation).polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery (D := K)
    (g := ((T.negative q.input q.middle q.output q.continuation q.autonomous).frames R hR).tube.map b)
    hRecovery hEquation hEnergy) rfl

/-- The exact positive coherent correction is read as its original
native recovery using only the three named predecessor conclusions. -/
theorem MovingBreakingClassAt.positive_nativeRecovery
    (T : RetainedMovingBreakingFrames W forward K lower (fun _ ↦ High) lowerBrane upperBrane δ
      Pm Pp Lm High Lp High Cm Cp)
    (hLm : Lm ⊆ Low) (hLp : Lp ⊆ Low) (hLo : ∀ s, lower s ⊆ Low)
    (q : PositiveBreakingChoice K lower (fun _ ↦ High) Pp Lp High) (R : ℝ)
    (h : MovingBreakingClassAt T hLm hLp hLo (Sum.inr q) R) :
    let t := T.positive q.output q.middle q.input q.continuation q.autonomous
    ∃ hR : t.start ≤ R, ∀ (b : StripW1p δ (t.frames R hR).planes 4),
      b ∈ (t.frames R hR).tube.region →
      ∀ (hRecovery : RecoveredMap (I := IM) lower (fun _ ↦ High)
          q.input.val q.output ((t.frames R hR).tube.map b))
        (hEquation : RecoveryEquation K ((t.frames R hR).tube.map b))
        (hEnergy : IntegrableOn
          (continuationDensity K ((t.frames R hR).tube.map b)) openStrip),
        (coefficientView hLo (nativeRecovery (D := K) (g := (t.frames R hR).tube.map b)
          hRecovery hEquation hEnergy)).polygonClass =
          (coefficientView hLo q.continuation).polygonClass +
          (coefficientView (fun _ ↦ hLp) q.autonomous.toContinuation).polygonClass := by
  obtain ⟨hR, hClass⟩ := h
  refine ⟨hR, ?_⟩
  intro b hb hRecovery hEquation hEnergy
  exact hClass b hb (nativeRecovery (D := K)
    (g := ((T.positive q.output q.middle q.input q.continuation q.autonomous).frames R hR).tube.map b)
    hRecovery hEquation hEnergy) rfl

end Moving

end JainFirst.Unconditional.ContinuationCoherentClass

end -- original exposed noncomputable section of NativeRecovery
end Original_NativeRecovery

