module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.ContinuationPhysicalEquation.Family

/-!
# The physical equation of the retained compact and moving breaking families

Every negative and positive matched pair is covered for the SAME supplied
retained family, at the original weight, original radius and every original
neck length. Physical smoothness is inherited from the separate recovery
step, and the zero is the original restored equation's zero. No native strip
or energy is assumed for the corrected map. Both moving directions are
included by the arbitrary `forward` parameter.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalEquation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

/-! ## One sphere-product datum -/

section RetainedCompact

variable {D : Type} [Fintype D]

-- the instance of the statement of the retained frames (ContinuationBreakingFrames/Paper.lean)
attribute [local instance] paperCompactJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The full regional pointwise-equation implication for both signs of
one supplied sphere-product datum. -/
structure CompactPhysicalEquation
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) : Prop where
  /-- Every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    FamilyPhysicalEquation (T.negative input x y w u).toBreakingFrameFamily
  /-- Every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    FamilyPhysicalEquation (T.positive output x y w u).toBreakingFrameFamily

/-- **The pointwise equation of retained sphere-product frames**, for every retained datum `T` (the one
selected by `retainedCompactBreakingFrames` included), from `0 ≤ δ` (the index of the family). -/
theorem compactPhysicalEquation (hδ : 0 ≤ δ)
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) : CompactPhysicalEquation T where
  negative input x y w u := familyPhysicalEquation hδ (T.negative input x y w u).toBreakingFrameFamily
  positive output x y w u := familyPhysicalEquation hδ (T.positive output x y w u).toBreakingFrameFamily

end RetainedCompact

/-! ## One edge-first datum -/

section RetainedMoving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

-- the instances of the statement of the retained frames (ContinuationBreakingFrames/Paper.lean)
attribute [local instance] paperMovingBaseNormedGroup paperMovingBaseNormedSpace
  paperMovingFeatureNormedSpace paperMovingFeatureDerivativeNormedSpace paperMovingJetNormedSpace
  paperMovingJetProper

-- (types spelled out: a local notation is hygienic inside `variable`)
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

/-- The full regional pointwise-equation implication for both signs of
one supplied edge-first datum and its original direction. -/
structure MovingPhysicalEquation
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) : Prop where
  /-- Every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    FamilyPhysicalEquation (T.negative input x y w u).toBreakingFrameFamily
  /-- Every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    FamilyPhysicalEquation (T.positive output x y w u).toBreakingFrameFamily

/-- **The pointwise equation of retained edge-first frames**, for every retained datum `T` (the one selected
by `retainedMovingBreakingFrames` included), from `0 ≤ δ` (the index of the family). -/
theorem movingPhysicalEquation (hδ : 0 ≤ δ)
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) : MovingPhysicalEquation T where
  negative input x y w u := familyPhysicalEquation hδ (T.negative input x y w u).toBreakingFrameFamily
  positive output x y w u := familyPhysicalEquation hδ (T.positive output x y w u).toBreakingFrameFamily

end RetainedMoving

end JainFirst.Unconditional.ContinuationPhysicalEquation
