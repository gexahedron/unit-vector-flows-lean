module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Pairwise.ContinuationNativeLabelledClass

/-! Read the original continuation map as a square in the fixed
coefficient labels. This only widens the lower **coefficient** label:
the initial solution retains its actual moving analytic trace. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationMovingCoefficientLabels

open Floer Floer.V4 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalBroken.Characters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 135000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

section NativeView

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : ContinuationData form}
  {lo : ChordInterval → Set M} {low high : Set M} {i o : C(ChordInterval,M)}

/-- A coefficient-only view of the same solution. The two full chord paths,
map, equation, every derivative and the finite-energy proof are unchanged. -/
def coefficientView (h : ∀ s, lo s ⊆ low)
    (u : ContinuationStrip A lo (fun _ ↦ high) i o) :
    ContinuationStrip A (fun _ ↦ low) (fun _ ↦ high) i o where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower s := h s (u.atLower s)
  atUpper := u.atUpper
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

/-- The same compactified map, its complete asymptotic paths and its
original physical density are the actual native data of the attached
square. No selected solution or cap is changed. -/
theorem coefficientView_nativeReadback (h : ∀ s, lo s ⊆ low)
    (u : ContinuationStrip A lo (fun _ ↦ high) i o) :
    (coefficientView h u).map = u.map ∧
      (∀ t, (coefficientView h u).map (chordStart,t) = o t ∧
        (coefficientView h u).map (chordFinish,t) = i t) ∧
      continuationDensity A (coefficientView h u).map = continuationDensity A u.map := by
  exact ⟨rfl, fun t ↦ ⟨u.atOutput t,u.atInput t⟩, rfl⟩

/-- Its class is the signed square of the original map and actual two
traces, using that fixed enlarged coefficient label only on the lower
side. In particular the orientation has not been reversed. -/
theorem coefficientView_class_readback (h : ∀ s, lo s ⊆ low)
    (u : ContinuationStrip A lo (fun _ ↦ high) i o) :
    (coefficientView h u).polygonClass =
      signedSquareClass (stripLabels low high) false true u.map
        (fun s ↦ h s (u.atLower s)) u.atUpper :=
  JainFirst.Unconditional.ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass (coefficientView h u)

end NativeView

section OriginalTracks

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- A limit of actual original lower trace values keeps the same coefficient
label even when its planar profile varies with the neck or the representatives.
The limit is supplied on its original filter; no refinement is selected. -/
theorem nativeLowerTrace_limit_mem {ι : Type} {l : Filter ι} [l.NeBot]
    {prof : ι → ℝ → ℝ} {v : ι → Target} {x : Target}
    (hlim : Tendsto v l (𝓝 x))
    (htrace : ∀ᶠ n in l, v n ∈ cobordismFixedBoundaryLower (prof n)
      (compactSupport edge (originalMovedLower G hRef upper hUpper a))) : x ∈ Low :=
  (isClosed_movingCoefficientLower G edge hRef upper hUpper a).mem_of_tendsto hlim
    (htrace.mono fun n hn ↦ physicalProfile_subset_movingCoefficientLower
      G edge hRef upper hUpper a (prof n) hn)

/-- This attaches the actual selected K track, in either direction. The input
keeps the original analytic lower track; this is only its coefficient view. -/
def movingStripCoefficientView
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)} (forward : Bool)
    (_u : ContinuationStrip A
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef upper hUpper W a forward) (fun _ ↦ High) i o) :
    ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i o := by
  exact coefficientView (A := A) (low := Low)
    (selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward) _u

/-- The same original view for every exact finite-neck relative clock and
either direction, left at its originally supplied relative datum. -/
def relativeStripCoefficientView
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)} (forward : Bool) (T : ℝ)
    (_u : ContinuationStrip A
      (Pairwise.NativeRelativeContinuationMoving.lowerTrack
        G edge hRef upper hUpper W a forward T) (fun _ ↦ High) i o) :
    ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i o := by
  exact coefficientView (A := A) (low := Low)
    (relativeTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward T) _u

@[simp] theorem movingStripCoefficientView_map
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)} (forward : Bool)
    (u : ContinuationStrip A
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef upper hUpper W a forward) (fun _ ↦ High) i o) :
    (movingStripCoefficientView G edge hRef upper hUpper hR W s a forward u).map = u.map := rfl

@[simp] theorem relativeStripCoefficientView_map
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)} (forward : Bool) (T : ℝ)
    (u : ContinuationStrip A
      (Pairwise.NativeRelativeContinuationMoving.lowerTrack
        G edge hRef upper hUpper W a forward T) (fun _ ↦ High) i o) :
    (relativeStripCoefficientView G edge hRef upper hUpper hR W s a forward T u).map = u.map := rfl

/-- An original autonomous escaping level with its literal planar
endpoint graph uses these same labels and complete chord paths. -/
def endpointStripCoefficientView (prof : ℝ → ℝ) {B : StripData Form}
    {x y : HamiltonianChord B (cobordismFixedBoundaryLower prof
      (compactSupport edge (originalMovedLower G hRef upper hUpper a))) High}
    (u : Strip B x y) :
    ContinuationStrip (ContinuationData.ofStripData B) (fun _ ↦ Low) (fun _ ↦ High)
      x.val y.val := by
  exact coefficientView (low := Low) (fun _ ↦ physicalProfile_subset_movingCoefficientLower
    G edge hRef upper hUpper a prof) u.toContinuation

local notation "Labels" =>
  commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s

/-- The exact class read by the already installed common normalization.
The equality transport identifies its preexisting upper label with the
actual upper brane; it does not transport or modify the physical square. -/
def installedMovingCoefficientClass
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (_u : ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i o) :
    PolygonClass (TopCat.of Target) Labels := by
  have he := commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s
  exact cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
    he.symm) _u.polygonClass

/-- Reading the installed class back with the exact upper-brane
presentation returns the original signed-square class. -/
theorem installedMovingCoefficientClass_readback
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (u : ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i o) :
    cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
      (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s))
      (installedMovingCoefficientClass G edge hRef upper hUpper hR s a u) =
      signedSquareClass (stripLabels Low High) false true u.map u.atLower u.atUpper := by
  simpa only [installedMovingCoefficientClass, cast_cast, cast_eq] using
    JainFirst.Unconditional.ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass u

end OriginalTracks

end JainFirst.Unconditional.ContinuationMovingCoefficientLabels

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_nativeReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_nativeReadback

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_class_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_class_readback

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass_readback

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.nativeLowerTrace_limit_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.nativeLowerTrace_limit_mem
