module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Paper
public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-! The exact installed retained moving K coefficient class on the same
regular weighted chart from the accepted native atlas, in either direction. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
open JainFirst.Pairwise.NativeCylindricalBroken.Characters JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

local instance regularWitnessMovingSphereDim : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance regularWitnessMovingSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance regularWitnessMovingSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUp : ∀ j, (sphereProductForm (Dart E)).Compatible (Up j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef Up hUp a U}
  (hQ : EndMembers G φ edge hRef Up hUp hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b



local notation "Target" => CylindricalTarget edge
local notation "RD" => RemainingDart edge
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "High" => (upperBrane edge hR s).support
local notation "Low" => movingCoefficientLower G edge hRef Up hUp a

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- Both true selected moving directions use the very same witnessed regular
chart and its original full chord paths. The result is equality of the
published installed retained K class, not just some auxiliary map's class. -/
theorem exists_retainedK_coefficientClass_neighborhood_of_regularAt
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters) {i o : C(ChordInterval,Target)}
    (u : ContinuationStrip (K.family.data c)
      (movingLowerTrack G edge hRef Up hUp WB a forward) (fun _ ↦ High) i o)
    {δ : ℝ} {lowerBrane upperBrane : ChordInterval → BraneData I Target}
    (hReg : NativeRegularAt (Z := Z) K.family δ (movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ High) lowerBrane upperBrane i o (c,u.map)) :
    ∃ U : Set C(Square,Target), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB a forward) (fun _ ↦ High) i o,
        v.map ∈ U → retainedK_coefficientClass hQ W K c u = retainedK_coefficientClass hQ W K c v := by
  let hIncl := selectedTrack_subset_movingCoefficientLower G edge hRef Up hUp a WB forward
  obtain ⟨U,hU,hCenter,hClass⟩ :=
    exists_native_coefficientView_class_neighborhood_of_regularAt hIncl u hReg
  refine ⟨U,hU,hCenter,fun v hv ↦ ?_⟩
  let hTy := congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
    (commonLabels_eq_nativeSupports G edge hRef Up hUp a hR s).symm
  simpa only [retainedK_coefficientClass, retainedK_coefficientView, movingStripCoefficientView,
    installedMovingCoefficientClass] using congrArg (cast hTy) (hClass v hv)

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_retainedK_coefficientClass_neighborhood_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_retainedK_coefficientClass_neighborhood_of_regularAt
