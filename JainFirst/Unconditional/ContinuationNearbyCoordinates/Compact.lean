module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetPreglue
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly

/-!
# Nearby-coordinate recovery for the retained compact breaking families

The original end certificates supply weighted membership of the physical
difference. The uniform inverse, traces and coordinate-value bound concern
the literal admissible family already retained by the frames construction.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

/-- Read the original smooth-embedding wrapper as the same sphere-product
inclusion, using its public coercion equality. -/
private theorem compactSphereProductInclusion_isometry (D : Type) [Fintype D] :
    Isometry (cobordismFixedBoundary_sphereProductInclusion D) := by
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  exact sphereProductInclusion_isometry D

variable {D : Type} [Fintype D]

attribute [local instance] assemblyJetProper

local notation "Point" => (ℝ × ℝ)
local notation "Target" => (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P Pouter : StripData form}
  {L₀ L₁ L₀outer L₁outer : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {δ : ℝ}

/-- Every admissible negative compact family has the original nearby
coordinates at the retained weight once its original level/end certificates
are read. The constants precede the neck and the nearby native solution. -/
theorem negativeCompact_nearbyCoordinates
    {input : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input.val x.val} {u : Strip P x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (B : BreakingBoundaryTraces T.toBreakingFrameFamily)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ∀ v : ContinuationStrip K lower upper input.val y.val,
      ContinuationStripFullEndJets v δ)
    (hu : ∀ R : ℝ, ∃ rate > δ,
      AmbientTailJets (incl ∘ stripMap (u.longitudinalShift R).map)
        (fun z : Point ↦ incl (y.val (chordParameter z.2))) true rate) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ
    (compactSphereProductInclusion_isometry D) B
  · apply actualReadout_of_fixedCoefficients T.coefficients
    intro f hf
    rw [T.frameFeature_eq f]
    exact T.readout_centre f hf
  · intro R hR v
    exact negativePreglue_ambientDifference_memLp C w u
      (T.preglue_at.at_length R hR) v hw (hv v) incl (incl).contMDiff (hu R) 4

/-- The positive compact breaking uses the same original family, with the
autonomous level translated by the prescribed negative neck length. -/
theorem positiveCompact_nearbyCoordinates
    {output : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output.val} {u : Strip P y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (B : BreakingBoundaryTraces T.toBreakingFrameFamily)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ∀ v : ContinuationStrip K lower upper y.val output.val,
      ContinuationStripFullEndJets v δ)
    (hu : ∀ R : ℝ, ∃ rate > δ,
      AmbientTailJets (incl ∘ stripMap (u.longitudinalShift (-R)).map)
        (fun z : Point ↦ incl (y.val (chordParameter z.2))) false rate) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ
    (compactSphereProductInclusion_isometry D) B
  · apply actualReadout_of_fixedCoefficients T.coefficients
    intro f hf
    rw [T.frameFeature_eq f]
    exact T.readout_centre f hf
  · intro R hR v
    exact positivePreglue_ambientDifference_memLp C w u
      (T.preglue_at.at_length R hR) v hw (hv v) incl (incl).contMDiff (hu R) 4

end JainFirst.Unconditional.ContinuationNearbyCoordinates
