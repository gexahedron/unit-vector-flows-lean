module

public import JainFirst.Unconditional.ContinuationJets.CoherentFamilies
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder

/-!
# Both signs of the same retained continuation frames

The statements quantify every matched pair in the supplied compact or moving
frame family. The source norm, weight, section, threshold, original zero and
literal tube map remain those of that supplied family. Geometric bootstrap
inputs are discharged by the original paper adapters.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

attribute [local instance] paperCompactJetProper paperMovingBaseNormedGroup
  paperMovingBaseNormedSpace paperMovingFeatureNormedSpace
  paperMovingFeatureDerivativeNormedSpace paperMovingJetNormedSpace paperMovingJetProper

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Full-sequence central and endpoint jets for every supplied compact
negative and positive breaking and every original coherent state function. -/
def CompactPhysicalJets
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyPhysicalJets (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyPhysicalJets (T.positive output x y w u).toPositiveBreakingFrames)

/-- Apply geometric bootstraps to the exact original compact frames. The
ambient sphere-product reader is isometric, so its physical displacement
estimate uses the unchanged weighted correction norm. -/
theorem compactPhysicalJets_of_upgrades
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hCentral : CentralJetUpgrade K lower upper)
    (hNegative : NegativeJetUpgrade K lower upper)
    (hPositive : PositiveJetUpgrade K lower upper) : CompactPhysicalJets T := by
  have hi : Isometry (cobordismFixedBoundary_sphereProductInclusion D) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using
        JainFirst.Floer.V4.sphereProductInclusion_isometry D
  exact ⟨fun input x y w u ↦ negativeFamilyPhysicalJets
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi hCentral hNegative,
    fun output x y w u ↦ positiveFamilyPhysicalJets
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi hCentral hPositive⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

variable {rW : ℝ} {hrW : 0 < rW}
  {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs of every original moving breaking, keeping the direction,
lower track, endpoint paths, and supplied frame family unchanged. -/
def MovingPhysicalJets
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyPhysicalJets (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyPhysicalJets (T.positive output x y w u).toPositiveBreakingFrames)

/-- The moving ambient reader is likewise isometric. No global compact
confinement or higher-derivative correction estimate is added. -/
theorem movingPhysicalJets_of_upgrades
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hCentral : CentralJetUpgrade K lower upper)
    (hNegative : NegativeJetUpgrade K lower upper)
    (hPositive : PositiveJetUpgrade K lower upper) : MovingPhysicalJets T := by
  have hi : Isometry (cobordismFixedBoundary_fullAmbientInclusion D) :=
    JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry D
  exact ⟨fun input x y w u ↦ negativeFamilyPhysicalJets
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi hCentral hNegative,
    fun output x y w u ↦ positiveFamilyPhysicalJets
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi hCentral hPositive⟩

end Moving

end JainFirst.Unconditional.ContinuationJets
