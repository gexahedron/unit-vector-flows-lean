module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.Family
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder

/-!
# Energy convergence in the original compact and moving retained families

Both signs range over every originally allowed matched pair.  The original
frame family, complete real neck tail, full endpoints, positive weight,
correction state and physical recovery are retained.  The concrete compact
and moving inclusions are isometries, and the original finite-dimensional
feature spaces discharge the generic analytic hypotheses.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationFiniteEnergy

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

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactEnergyFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  infer_instance

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Full real-neck energy convergence for both signs of every allowed
breaking in the supplied original compact frame family. -/
def CompactEnergyConvergence
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyEnergyConvergence (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyEnergyConvergence (T.positive output x y w u).toPositiveBreakingFrames)

/-- The original compact geometry and original end estimates prove the
complete retained-family energy conclusion, without any class-area premise. -/
theorem compactEnergyConvergence [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    CompactEnergyConvergence T := by
  have hi : Isometry (cobordismFixedBoundary_sphereProductInclusion D) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using
        JainFirst.Floer.V4.sphereProductInclusion_isometry D
  exact ⟨fun input x y w u ↦ negativeFamilyEnergyConvergence
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi hRates hLevels hm hp,
    fun output x y w u ↦ positiveFamilyEnergyConvergence
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi hRates hLevels hm hp⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))

local instance movingEnergyFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  infer_instance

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

/-- Both signs and both original moving directions retain their complete
real-neck energy limits, original tracks, and original supplied frames. -/
def MovingEnergyConvergence
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyEnergyConvergence (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyEnergyConvergence (T.positive output x y w u).toPositiveBreakingFrames)

/-- The complete moving-family conclusion follows from the same original
rate, chord and exact-collar facts. The common compact carrier is derived
from the original reader inside the proof. -/
theorem movingEnergyConvergence [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    MovingEnergyConvergence T := by
  have hi : Isometry (cobordismFixedBoundary_fullAmbientInclusion D) :=
    JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry D
  exact ⟨fun input x y w u ↦ negativeFamilyEnergyConvergence
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi hRates hLevels hm hp,
    fun output x y w u ↦ positiveFamilyEnergyConvergence
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi hRates hLevels hm hp⟩

end Moving

end JainFirst.Unconditional.ContinuationEnergyConvergence
