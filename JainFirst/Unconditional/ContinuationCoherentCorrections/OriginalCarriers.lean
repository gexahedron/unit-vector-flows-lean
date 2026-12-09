module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData
public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-!
# Literal original compact and moving breaking readers

An index consists of the existing sign, endpoints and matched strips. The
reader records exactly the corresponding supplied retained frame. No
parametrized strip space is assumed finite, and no new frame is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingNonlinear
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactOriginalJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The existing matched-pair index for the literal original compact datum.
This type is not asserted finite; the carrier action supplies a finite
selection of allowed native representatives from it. -/
abbrev CompactBreakingIndex
    (_T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Type :=
  BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p

/-- Read the original sign, pair and frame without another selection. -/
def compactOriginalFrame
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (b : CompactBreakingIndex T) : OriginalFrameData δ :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      OriginalFrameData.ofFrames (T.negative input x y w u).toBreakingFrameFamily
  | .inr ⟨output, x, y, w, u⟩ =>
      OriginalFrameData.ofFrames (T.positive output x y w u).toBreakingFrameFamily

/-- The original compact residual theorem is read on that same frame. -/
theorem compactOriginalFrame_residual
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hResidual : CompactResidualBounds T) (b : CompactBreakingIndex T) :
    ResidualDecay (compactOriginalFrame T b).frames := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact hResidual.1 input x y w u
  · exact hResidual.2 output x y w u

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance movingOriginalBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingOriginalBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingOriginalFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingOriginalFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingOriginalJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingOriginalJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The same existing matched-pair index for a literal moving datum. -/
abbrev MovingBreakingIndex
    (_T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Type :=
  BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p

/-- Both breaking signs retain the original moving direction and data. -/
def movingOriginalFrame
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (b : MovingBreakingIndex T) : OriginalFrameData δ :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      OriginalFrameData.ofFrames (T.negative input x y w u).toBreakingFrameFamily
  | .inr ⟨output, x, y, w, u⟩ =>
      OriginalFrameData.ofFrames (T.positive output x y w u).toBreakingFrameFamily

/-- The moving residual theorem is attached to the same retained frame. -/
theorem movingOriginalFrame_residual
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hResidual : MovingResidualBounds T) (b : MovingBreakingIndex T) :
    ResidualDecay (movingOriginalFrame T b).frames := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact hResidual.1 input x y w u
  · exact hResidual.2 output x y w u

end Moving

end JainFirst.Unconditional.ContinuationCoherentCorrections
