module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation

/-! Interior continuity of the actual installed coefficient weight of the
selected moving K member. The same complete physical native map gives the
fibre topology, and the same coefficient labels and units are evaluated for
both moving directions. -/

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
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

local instance regularWitnessMovingInteriorSphereDim : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance regularWitnessMovingInteriorSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance regularWitnessMovingInteriorSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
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
local notation "High" => (upperBrane edge hR s).support

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- The installed weight, viewed in its coefficient field, is continuous
on the original moving native interior, with full end paths fixed. -/
theorem continuous_retainedK_installedWeight_of_regularAt
    {Y F : Type} [TopologicalSpace Y] [Field F] [TopologicalSpace F]
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters) {i o : C(ChordInterval,Target)}
    (read : Y → ContinuationStrip (K.family.data c)
      (movingLowerTrack G edge hRef Up hUp WB a forward) (fun _ ↦ High) i o)
    (hMap : Continuous fun y ↦ (read y).map)
    {δ : ℝ} {lowerBrane upperBrane : ChordInterval → BraneData I Target}
    (hReg : ∀ y,
      NativeRegularAt (Z := Z) K.family δ (movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ High) lowerBrane upperBrane i o (c,(read y).map))
    (f : E → Fˣ) :
    Continuous fun y ↦ ((installedClassWeight G φ edge hRef Up hUp hR s a f
      (retainedK_coefficientClass hQ W K c (read y)) : Fˣ) : F) := by
  apply continuous_def.2
  intro A hA
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨U,hU,hyU,hEq⟩ :=
    exists_retainedK_coefficientClass_neighborhood_of_regularAt hQ W s p b K c (read y) (hReg y)
  have hNear : (fun z ↦ (read z).map) ⁻¹' U ∈ 𝓝 y := (hU.preimage hMap).mem_nhds hyU
  refine Filter.mem_of_superset hNear fun z hz ↦ ?_
  change (read z).map ∈ U at hz
  change ((installedClassWeight G φ edge hRef Up hUp hR s a f
    (retainedK_coefficientClass hQ W K c (read y)) : Fˣ) : F) ∈ A at hy
  change ((installedClassWeight G φ edge hRef Up hUp hR s a f
    (retainedK_coefficientClass hQ W K c (read z)) : Fˣ) : F) ∈ A
  rw [← hEq (read z) hz]
  exact hy

end JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

/-- info: 'JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.continuous_retainedK_installedWeight_of_regularAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.continuous_retainedK_installedWeight_of_regularAt
