module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetPreglue
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry

/-!
# Nearby-coordinate recovery for the retained moving breaking families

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

/-- The literal full ambient inclusion is a product of factor isometries.
This is the factorwise proof from
`JainFirst/Unconditional/CrossBlock/Compactness/Cylinder.lean`. -/
private theorem movingFullAmbientInclusion_isometry (D : Type) [Fintype D] :
    Isometry (cobordismFixedBoundary_fullAmbientInclusion D) := by
  have h : ⇑(cobordismFixedBoundary_fullAmbientInclusion D) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion D) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  rw [h]
  exact (isometry_id.prodMap (isometry_subtype_coe.prodMap isometry_subtype_coe)).prodMap
    (sphereProductInclusion_isometry D)

variable {D : Type} [Fintype D]

local notation "Point" => (ℝ × ℝ)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}

variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {P Pouter : StripData form}
  {L₀ L₁ L₀outer L₁outer : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {δ : ℝ}

/-- Every admissible negative moving family has the original nearby
coordinates at the retained weight once its original level/end certificates
are read. The constants precede the neck and the nearby native solution. -/
theorem negativeMoving_nearbyCoordinates
    {input : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input.val x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (B : BreakingBoundaryTraces T.toBreakingFrameFamily)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ∀ v : ContinuationStrip K lower upper input.val y.val,
      ContinuationStripFullEndJets v δ)
    (hu : ∀ R : ℝ, ∃ rate > δ,
      AmbientTailJets (incl ∘ stripMap (u.longitudinalShift R).map)
        (fun z : Point ↦ incl (y.val (chordParameter z.2))) true rate) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ
    (movingFullAmbientInclusion_isometry D) B
  · exact moving_actualReadout_of_fixedCoefficients W T.coefficients T.baseReadout
      T.baseReadout_smooth T.readout_eq T.frameFeature_eq T.baseReadout_centre
  · intro R hR v
    exact negativePreglue_ambientDifference_memLp C w u
      (T.preglue_at.at_length R hR) v hw (hv v) incl (incl).contMDiff (hu R) 4

/-- The positive moving breaking uses the same original family, with the
autonomous level translated by the prescribed negative neck length. -/
theorem positiveMoving_nearbyCoordinates
    {output : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output.val} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (B : BreakingBoundaryTraces T.toBreakingFrameFamily)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ∀ v : ContinuationStrip K lower upper y.val output.val,
      ContinuationStripFullEndJets v δ)
    (hu : ∀ R : ℝ, ∃ rate > δ,
      AmbientTailJets (incl ∘ stripMap (u.longitudinalShift (-R)).map)
        (fun z : Point ↦ incl (y.val (chordParameter z.2))) false rate) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ
    (movingFullAmbientInclusion_isometry D) B
  · exact moving_actualReadout_of_fixedCoefficients W T.coefficients T.baseReadout
      T.baseReadout_smooth T.readout_eq T.frameFeature_eq T.baseReadout_centre
  · intro R hR v
    exact positivePreglue_ambientDifference_memLp C w u
      (T.preglue_at.at_length R hR) v hw (hv v) incl (incl).contMDiff (hu R) 4

end JainFirst.Unconditional.ContinuationNearbyCoordinates
