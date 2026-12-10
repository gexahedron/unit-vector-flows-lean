module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
public import JainFirst.Unconditional.ContinuationIdentityFace.Weights

/-!
# The original relative coefficient at the zero-neck face

The relative continuation solution is read in its already installed common
coefficient labels. Its class agrees with the autonomous reading of the
same zero-neck solution because both are the signed square of the literal
original map. The original upper-label equality, full chord paths and
inverse-circulation character are retained. Stationarity therefore gives
zero class and coefficient one for the original relative view itself.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Selection
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "Λ" => HilbertParameters
local notation "Target" =>
  JainFirst.Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget edge
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Common" => JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLabels
  G edge (movingCoefficientHeightImage hRef Up hUp a) hR s
local notation "Low" => movingCoefficientLower G edge hRef Up hUp a
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : Λ) (c : Λ × Λ)
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u₀ : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus 0 c)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward 0)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The native relative coefficient class at zero neck equals the
autonomous class of the same original square, in the same common labels.
No stationarity, equation replacement or coefficient normalization is assumed. -/
theorem nativeZero_installedClass_eq_autonomousClass :
    installedMovingCoefficientClass G edge hRef Up hUp hR s a
      (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u₀) =
    installedMovingCoefficientClass G edge hRef Up hUp hR s a
      (autonomousCoefficientView G edge hRef Up hUp hR s a
        (profile WB forward 0 chordStart)
        (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀)) := by
  let hLabels : Common = stripLabels Low High :=
    commonLabels_eq_nativeSupports G edge hRef Up hUp a hR s
  let hType := congrArg (fun L : Bool → Set Target ↦
    ↥(PolygonClass (TopCat.of Target) L)) hLabels
  apply (cast_inj hType).1
  rw [installedMovingCoefficientClass_readback, installedMovingCoefficientClass_readback]
  rfl

/-- Stationarity of the actual zero-neck strip kills its full original
relative continuation class, not merely its area or one character value. -/
theorem nativeZero_stationary_installedClass_eq_zero
    (hu : ¬ (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀).Nonstationary) :
    installedMovingCoefficientClass G edge hRef Up hUp hR s a
      (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u₀) = 0 := by
  rw [nativeZero_installedClass_eq_autonomousClass hQ W s p b
    Kplus Kminus bplus bminus c u₀]
  exact stationary_autonomousCoefficientClass_eq_zero G edge hRef Up hUp hR s a
    (profile WB forward 0 chordStart)
    (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀) hu

/-- The exact installed inverse-circulation coefficient of the original
relative zero-neck solution is one for its original edge units. -/
theorem nativeZero_stationary_installedWeight_eq_one
    {K : Type} [Field K] (f : E → Kˣ)
    (hu : ¬ (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀).Nonstationary) :
    installedContinuationWeight G φ edge hRef Up hUp hR s a f
      (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u₀) = 1 := by
  change installedClassWeight G φ edge hRef Up hUp hR s a f
    (installedMovingCoefficientClass G edge hRef Up hUp hR s a
      (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u₀)) = 1
  rw [nativeZero_installedClass_eq_autonomousClass hQ W s p b
    Kplus Kminus bplus bminus c u₀]
  exact stationary_installedContinuationWeight_eq_one G φ edge hRef Up hUp hR s a
    (profile WB forward 0 chordStart) f
    (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀) hu

end JainFirst.Unconditional.ContinuationIdentityFace

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_installedClass_eq_autonomousClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_installedClass_eq_autonomousClass

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedClass_eq_zero

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedWeight_eq_one
