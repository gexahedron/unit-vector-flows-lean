module

public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily

/-! Pass from the retained moving equation and its actual gauges to the original physical slice. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEndJets

set_option quotPrecheck false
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


variable [ProperSpace Wm] [ProperSpace Wp]

theorem moving_phase_predecessor
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) (h : JainFirst.Unconditional.ContinuationEquationContinuity.RetainedMovingIsContinuous T) :
    RetainedMovingPhasePredecessor T hδ := by
  constructor
  · intro z x y w u
    obtain ⟨hn,hc⟩ := h.1 z x y w u
    refine ⟨hn,?_⟩
    intro a
    obtain ⟨G,hG⟩ := hc a
    obtain ⟨ρ,hρ,U,hU,ha,hmap,_,_,hnative⟩ := (hG hδ).2.2
    exact ⟨G,ρ,hρ,U,hU,ha,hmap,hnative⟩
  · intro z x y w u
    obtain ⟨hn,hc⟩ := h.2 z x y w u
    refine ⟨hn,?_⟩
    intro a
    obtain ⟨G,hG⟩ := hc a
    obtain ⟨ρ,hρ,U,hU,ha,hmap,_,_,hnative⟩ := (hG hδ).2.2
    exact ⟨G,ρ,hρ,U,hU,ha,hmap,hnative⟩

end JainFirst.Unconditional.FixedContinuationInverse
