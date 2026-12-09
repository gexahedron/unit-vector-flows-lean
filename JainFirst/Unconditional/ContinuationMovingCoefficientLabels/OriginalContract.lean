module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
public import JainFirst.Floer.ContinuationEnergy

/-!
# The original fixed-label attachment, with its native readbacks

The lower coefficient label in the paper is the single cylinder over the
original Hamiltonian image.  Its analytic moving boundary is retained.
The generic profile construction below applies at every compactified source
point, and its limit statement uses the caller's original filter.  The paper
consumers use the supplied selected K families and the literal relative H
datum, including their complete ordered chord paths.

The released Geometry and NativeView implementations are reused unchanged.
The retained consumers use the literal expressions of the existing Paper
wrappers, without importing that optional puncture-removal adapter.
No family-existence, class-conservation, or gluing assertion is made here.
The fixed coefficient class is read in the already installed PolygonClass,
using the original signed physical square.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationMovingCoefficientLabels

open JainFirst.Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalBroken.Characters
open Pairwise.NativeCylindricalSelectedComparison
open CylindricalEndData CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 135000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

section NativeReadback

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : Floer.ContinuationData form}
  {lo : ChordInterval → Set M} {low high : Set M} {i o : C(ChordInterval, M)}

/-- Enlarging the coefficient label preserves the literal integral of the
original continuation density, not only its finiteness. -/
theorem coefficientView_energy (h : ∀ q, lo q ⊆ low)
    (u : ContinuationStrip A lo (fun _ ↦ high) i o) :
    (coefficientView h u).energy = u.energy := rfl

/-- The coefficient view still has the original analytic lower trace at
every compactified point, including both ends and all four corners. -/
theorem coefficientView_originalLowerTrace (h : ∀ q, lo q ⊆ low)
    (u : ContinuationStrip A lo (fun _ ↦ high) i o) :
    ∀ q, (coefficientView h u).map (q, chordStart) ∈ lo q := u.atLower

end NativeReadback

section EveryProfile

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" =>
  commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s
local notation "Track" prof:max =>
  cobordismFixedBoundaryLower prof
    (compactSupport edge (originalMovedLower G hRef upper hUpper a))

/-- Every source-dependent planar profile uses the same fixed coefficient
label.  The geometric datum, physical square and complete ends are those of
the supplied native solution. -/
def profileCoefficientView
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (prof : ChordInterval → ℝ → ℝ)
    (u : ContinuationStrip A (fun q ↦ Track (prof q)) (fun _ ↦ High) i o) :
    ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i o :=
  coefficientView
    (fun q ↦ physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a (prof q)) u

/-- The all-profile attachment retains the full original maps, analytic
traces, ordered ends, density and energy.  The upper label is unchanged. -/
theorem profileCoefficientView_readback
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (prof : ChordInterval → ℝ → ℝ)
    (u : ContinuationStrip A (fun q ↦ Track (prof q)) (fun _ ↦ High) i o) :
    (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map = u.map ∧
      (∀ t, (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (chordStart, t) = o t ∧
        (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (chordFinish, t) = i t) ∧
      (∀ q, (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (q, chordStart) ∈ Track (prof q) ∧
        (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (q, chordStart) ∈ Low) ∧
      (∀ q, (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map
        (q, chordFinish) ∈ High) ∧
      continuationDensity A
          (profileCoefficientView G edge hRef upper hUpper hR s a prof u).map =
        continuationDensity A u.map ∧
      (profileCoefficientView G edge hRef upper hUpper hR s a prof u).energy = u.energy := by
  refine ⟨rfl, fun t ↦ ⟨u.atOutput t, u.atInput t⟩, ?_, u.atUpper, rfl, rfl⟩
  intro q
  exact ⟨u.atLower q, physicalProfile_subset_movingCoefficientLower
    G edge hRef upper hUpper a (prof q) (u.atLower q)⟩

/-- The all-profile square in the already installed coefficient module. -/
def profileCoefficientClass
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (prof : ChordInterval → ℝ → ℝ)
    (u : ContinuationStrip A (fun q ↦ Track (prof q)) (fun _ ↦ High) i o) :
    PolygonClass (TopCat.of Target) Labels :=
  installedMovingCoefficientClass G edge hRef upper hUpper hR s a
    (profileCoefficientView G edge hRef upper hUpper hR s a prof u)

/-- The installed all-profile class is the original signed physical square;
its upper side is the original one and no class identity is assumed. -/
theorem profileCoefficientClass_readback
    {A : Floer.ContinuationData Form} {i o : C(ChordInterval, Target)}
    (prof : ChordInterval → ℝ → ℝ)
    (u : ContinuationStrip A (fun q ↦ Track (prof q)) (fun _ ↦ High) i o) :
    cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
      (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s))
      (profileCoefficientClass G edge hRef upper hUpper hR s a prof u) =
      signedSquareClass (stripLabels Low High) false true u.map
        (fun q ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a (prof q) (u.atLower q)) u.atUpper := by
  exact installedMovingCoefficientClass_readback G edge hRef upper hUpper hR s a
    (profileCoefficientView G edge hRef upper hUpper hR s a prof u)

/-- Limits of actual moving traces use the same fixed pair of labels on
the original filter.  The profiles may vary with the index and source point;
there is no new extraction, convergence-rate or confinement premise. -/
theorem physicalBoundaryLimits_coefficientTraces
    {ι : Type} {l : Filter ι} [l.NeBot]
    {prof : ι → ChordInterval → ℝ → ℝ}
    {v : ι → ChordInterval × ChordInterval → Target}
    {w : ChordInterval × ChordInterval → Target}
    (hlim : ∀ q, Tendsto (fun n ↦ v n q) l (𝓝 (w q)))
    (hlo : ∀ q, ∀ᶠ n in l, v n (q, chordStart) ∈ Track (prof n q))
    (hhi : ∀ q, ∀ᶠ n in l, v n (q, chordFinish) ∈ High) :
    (∀ q, w (q, chordStart) ∈ Low) ∧ (∀ q, w (q, chordFinish) ∈ High) := by
  have hClosed : IsClosed High :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  exact ⟨fun q ↦ nativeLowerTrace_limit_mem G edge hRef upper hUpper a
      (hlim (q, chordStart)) (hlo q),
    fun q ↦ hClosed.mem_of_tendsto (hlim (q, chordFinish)) (hhi q)⟩

/-- An autonomous end profile retains the original full chord paths and
the energy of its actual strip when read in the common coefficient labels. -/
theorem endpointStripCoefficientView_readback
    (prof : ℝ → ℝ) {B : StripData Form}
    {x y : HamiltonianChord B (Track prof) High} (u : Strip B x y) :
    (endpointStripCoefficientView G edge hRef upper hUpper hR s a prof u).map = u.map ∧
      (∀ t, (endpointStripCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (chordStart, t) = y.val t ∧
        (endpointStripCoefficientView G edge hRef upper hUpper hR s a prof u).map
          (chordFinish, t) = x.val t) ∧
      (∀ q, (endpointStripCoefficientView G edge hRef upper hUpper hR s a prof u).map
        (q, chordStart) ∈ Track prof) ∧
      (endpointStripCoefficientView G edge hRef upper hUpper hR s a prof u).energy = u.energy := by
  exact ⟨rfl, fun t ↦ ⟨u.atOutput t, u.atInput t⟩, u.atLower, rfl⟩

end EveryProfile

section RetainedPaper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}
  {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters)

local notation "Target" => CylindricalTarget edge
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "KTrack" => Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward
local notation "HTrack" T:max => Pairwise.NativeRelativeContinuationMoving.lowerTrack
  G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T
local notation "HData" T:max c:max => Pairwise.NativeRelativeContinuationMoving.selectedData
  hQ W Kfirst Ksecond bfirst bsecond T c

-- These are exactly the bodies of retainedK_coefficientView and
-- retainedH_coefficientView in Paper.lean, with the same data and parameters.
local notation "KView" c:max u:max => movingStripCoefficientView
  (A := Kfirst.family.data c) G edge hRef upper hUpper hR
  (NativeCylindricalAdmissible.bufferedWindow W) s a forward u
local notation "HView" T:max c:max u:max => relativeStripCoefficientView
  (A := HData T c) G edge hRef upper hUpper hR
  (NativeCylindricalAdmissible.bufferedWindow W) s a forward T u

/-- The exact supplied selected K member, in either comparison direction,
keeps its full map, both ordered ends, analytic lower boundary, density and
energy when viewed with the installed fixed coefficient labels. -/
theorem retainedK_originalReadback
    {i o : C(ChordInterval, Target)} (c : HilbertParameters)
    (u : ContinuationStrip (Kfirst.family.data c) KTrack (fun _ ↦ High) i o) :
    (KView c u).map = u.map ∧
      (∀ t, (KView c u).map (chordStart, t) = o t ∧
        (KView c u).map (chordFinish, t) = i t) ∧
      (∀ q, (KView c u).map (q, chordStart) ∈ KTrack q ∧
        (KView c u).map (q, chordFinish) ∈ High) ∧
      continuationDensity (Kfirst.family.data c) (KView c u).map =
        continuationDensity (Kfirst.family.data c) u.map ∧
      (KView c u).energy = u.energy := by
  exact ⟨rfl, fun t ↦ ⟨u.atOutput t, u.atInput t⟩,
    fun q ↦ ⟨u.atLower q, u.atUpper q⟩, rfl, rfl⟩

/-- Read the original selected K square in the already installed integral
class module.  The exact upper side and square orientation are retained. -/
theorem retainedK_originalClass
    {i o : C(ChordInterval, Target)} (c : HilbertParameters)
    (u : ContinuationStrip (Kfirst.family.data c) KTrack (fun _ ↦ High) i o) :
    cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
      (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s))
      (installedMovingCoefficientClass (A := Kfirst.family.data c)
        G edge hRef upper hUpper hR s a (KView c u)) =
      signedSquareClass (stripLabels Low High) false true u.map
        (fun q ↦ selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a
          (NativeCylindricalAdmissible.bufferedWindow W) forward q (u.atLower q)) u.atUpper := by
  exact installedMovingCoefficientClass_readback G edge hRef upper hUpper hR s a
    (KView c u)

/-- The exact relative datum at the caller's T and c has the same complete
readback.  No new homotopy, regular member, positive neck or smaller region
is selected, and the same analytic moving trace is still satisfied. -/
theorem retainedH_originalReadback
    {i o : C(ChordInterval, Target)} (T : ℝ) (c : HilbertParameters)
    (u : ContinuationStrip (HData T c) (HTrack T) (fun _ ↦ High) i o) :
    (HView T c u).map = u.map ∧
      (∀ t, (HView T c u).map
          (chordStart, t) = o t ∧
        (HView T c u).map
          (chordFinish, t) = i t) ∧
      (∀ q, (HView T c u).map
          (q, chordStart) ∈ (HTrack T) q ∧
        (HView T c u).map
          (q, chordFinish) ∈ High) ∧
      continuationDensity (HData T c)
          (HView T c u).map =
        continuationDensity (HData T c) u.map ∧
      (HView T c u).energy = u.energy := by
  exact ⟨rfl, fun t ↦ ⟨u.atOutput t, u.atInput t⟩,
    fun q ↦ ⟨u.atLower q, u.atUpper q⟩, rfl, rfl⟩

/-- The same relative H square has its class in precisely the same fixed
installed PolygonClass as K, at every supplied neck and member. -/
theorem retainedH_originalClass
    {i o : C(ChordInterval, Target)} (T : ℝ) (c : HilbertParameters)
    (u : ContinuationStrip (HData T c) (HTrack T) (fun _ ↦ High) i o) :
    cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
      (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s))
      (installedMovingCoefficientClass (A := HData T c)
        G edge hRef upper hUpper hR s a (HView T c u)) =
      signedSquareClass (stripLabels Low High) false true u.map
        (fun q ↦ relativeTrack_subset_movingCoefficientLower G edge hRef upper hUpper a
          (NativeCylindricalAdmissible.bufferedWindow W) forward T q (u.atLower q)) u.atUpper := by
  exact installedMovingCoefficientClass_readback G edge hRef upper hUpper hR s a
    (HView T c u)

end RetainedPaper

end JainFirst.Unconditional.ContinuationMovingCoefficientLabels
