module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Families
public import JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter
public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Native continuity on the retained continuation rays

The statements quantify over the original threshold, state function and
source gauges. Both breaking signs use their original frame family and
original compactified physical map. The producer background certificate is read from the same supplied family.
The resulting evaluation is valid for any originally supplied source gauges.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Unconditional.ContinuationEquationContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]

attribute [local instance] compactContinuityJetProper movingContinuityBaseNormedGroup
  movingContinuityBaseNormedSpace movingContinuityFeatureNormedSpace
  movingContinuityFeatureDerivativeNormedSpace movingContinuityJetNormedSpace
  movingContinuityJetProper movingFramesTraceAtlas movingFramesTraceManifold

section Compact

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained compact certificate proves compact-open continuity
of the same coherent recovery maps on every original closed neck ray. -/
theorem compactRecoveryContinuity
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ)
    (hContinuous : RetainedCompactIsContinuous T) : CompactRecoveryContinuity T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨G, hG⟩ := (hContinuous.1 input x y w u).2 ⟨S.start, le_rfl⟩
    exact tubeRayContinuity_of_regional
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ
      (fun a gauge ↦ regionalReadoutContinuous_of_background
        (fun R : Ici S.start ↦ S.frames R R.property) gauge hδ (hG hδ).1)
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨G, hG⟩ := (hContinuous.2 output x y w u).2 ⟨S.start, le_rfl⟩
    exact tubeRayContinuity_of_regional
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ
      (fun a gauge ↦ regionalReadoutContinuous_of_background
        (fun R : Ici S.start ↦ S.frames R R.property) gauge hδ (hG hδ).1)

end Compact

section Moving

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained moving certificate proves compact-open continuity
of the same coherent recovery maps on every original closed neck ray. -/
theorem movingRecoveryContinuity
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ)
    (hContinuous : RetainedMovingIsContinuous T) : MovingRecoveryContinuity T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨G, hG⟩ := (hContinuous.1 input x y w u).2 ⟨S.start, le_rfl⟩
    exact tubeRayContinuity_of_regional
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ
      (fun a gauge ↦ regionalReadoutContinuous_of_background
        (fun R : Ici S.start ↦ S.frames R R.property) gauge hδ (hG hδ).1)
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨G, hG⟩ := (hContinuous.2 output x y w u).2 ⟨S.start, le_rfl⟩
    exact tubeRayContinuity_of_regional
      (fun R : Ici S.start ↦ (S.frames R R.property).tube) hδ
      (fun a gauge ↦ regionalReadoutContinuous_of_background
        (fun R : Ici S.start ↦ S.frames R R.property) gauge hδ (hG hδ).1)

end Moving

end JainFirst.Unconditional.ContinuationNativeContinuity
