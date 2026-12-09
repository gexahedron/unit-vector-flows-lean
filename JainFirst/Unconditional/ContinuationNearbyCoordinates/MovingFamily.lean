module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Moving
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.EndChords
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper

/-!
# Every original moving breaking at the same endpoint weight

Complete endpoint paths are recovered from the original native strip, and the
published endpoint estimates are applied at the existing weight. The resulting
statement quantifies over the full retained carrier, including inputs initially
specified only as continuous complete paths.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {D : Type} [Fintype D]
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

/-- The complete original moving carrier, both sides of every matched
breaking, with the same retained frames and full endpoint paths. -/
def MovingNearbyCoordinatesOf
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    NearbyCoordinates (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    NearbyCoordinates (T.positive output x y w u).toBreakingFrameFamily)

/-- Both original endpoint estimates discharge all native-strip and
autonomous-level decay inputs of the retained moving family. -/
theorem movingNearbyCoordinatesOf
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (B : RetainedMovingBoundaryTraces T)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper
      Pm Pp L₀m L₁m L₀p L₁p)
    (hm : EndpointEndJets Pm L₀m L₁m δ) (hp : EndpointEndJets Pp L₀p L₁p δ)
    {sm sp : ℝ}
    (hKm : K.ExactOnStripData Pm (cobordismFixedBoundary_endRay true sm))
    (hKp : K.ExactOnStripData Pp (cobordismFixedBoundary_endRay false sp))
    (hLm : ∀ s ∈ cobordismFixedBoundary_endRay true sm, lower (stripParameter s) = L₀m)
    (hUm : ∀ s ∈ cobordismFixedBoundary_endRay true sm, upper (stripParameter s) = L₁m)
    (hLp : ∀ s ∈ cobordismFixedBoundary_endRay false sp, lower (stripParameter s) = L₀p)
    (hUp : ∀ s ∈ cobordismFixedBoundary_endRay false sp, upper (stripParameter s) = L₁p) :
    MovingNearbyCoordinatesOf T := by
  constructor
  · intro input x y w u
    obtain ⟨_, xp, _, hInput⟩ := exists_endChords_of_native hLevels w
    subst input
    apply negativeMoving_nearbyCoordinates (T.negative xp.val x y w u) hδ
      (B.negative xp.val x y w u)
    · exact fullEndJets_of_endpointSuppliers hm hp hKm hKp hLm hUm hLp hUp w
    · intro v
      exact fullEndJets_of_endpointSuppliers hm hp hKm hKp hLm hUm hLp hUp v
    · intro R
      exact autonomousEndJets_of_endpointSupplier hm (u.longitudinalShift R) true incl (incl).contMDiff
  · intro output x y w u
    obtain ⟨xm, _, hOutput, _⟩ := exists_endChords_of_native hLevels w
    subst output
    apply positiveMoving_nearbyCoordinates (T.positive xm.val x y w u) hδ
      (B.positive xm.val x y w u)
    · exact fullEndJets_of_endpointSuppliers hm hp hKm hKp hLm hUm hLp hUp w
    · intro v
      exact fullEndJets_of_endpointSuppliers hm hp hKm hKp hLm hUm hLp hUp v
    · intro R
      exact autonomousEndJets_of_endpointSupplier hp (u.longitudinalShift (-R)) false incl (incl).contMDiff

end JainFirst.Unconditional.ContinuationNearbyCoordinates
