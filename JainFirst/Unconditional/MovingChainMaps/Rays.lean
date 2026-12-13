module

public import JainFirst.Unconditional.MovingChainMaps.Slice
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Paper
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Paper
public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained
public import JainFirst.Unconditional.ContinuationPreglueResidual.Main
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily

/-! Apply the slice construction to both signs of the same selected moving problem. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Unconditional.FixedContinuationCoverage
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.ContinuationFiniteEnergy
  JainFirst.Unconditional.ContinuationSmoothRecovery
  JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPreglueCloseness
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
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


variable [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]

local notation "SliceFor" u:max A:max shift:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start A) ↦
    (BreakingFrameFamily.frames A R R.property).tube) shift hδ


local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local instance compareBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4096

structure MovingRayData
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop where
  continuous : JainFirst.Unconditional.ContinuationEquationContinuity.RetainedMovingIsContinuous T
  smooth : MovingSmoothRecovery T
  energy : MovingFiniteEnergy T
  decay : MovingResidualBounds T
  cover : MovingCoverage T hδ

variable {T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ
    Pm Pp L₀m L₁m L₀p L₁p Cm Cp} {hδ : 0 ≤ δ}

theorem negative_ray_data
    (hω : form.IsNondegenerate) (h : MovingRayData T hδ)
    (i : HamiltonianChord Pp L₀p L₁p) (z o : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper i.val z.val) (u : Strip Pm z o)
    (p : SliceFor u (T.negative i.val z o w u).toBreakingFrameFamily id hδ)
    (hi : Nonempty (FramedSliceInverse (T.negative i.val z o w u).toBreakingFrameFamily
      (physicalPhaseExtension p))) :
    CoveredRay K lower upper i.val o.val false w.map u.map (w.energy + u.energy) := by
  let A := T.negative i.val z o w u
  have he := JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry D
  exact covered_ray_of_slice (T := A.toBreakingFrameFamily) (u := u) (shift := id) p hω he
    (h.smooth.1 i.val z o w u) (h.energy.1 i.val z o w u) (h.continuous.1 i.val z o w u).2
    (h.decay.1 i.val z o w u) hi w.map _ (negative_follows (Cm z) w u A.preglue_at)
    (h.cover.1 i z o w u p)

theorem positive_ray_data
    (hω : form.IsNondegenerate) (h : MovingRayData T hδ)
    (o : HamiltonianChord Pm L₀m L₁m) (z i : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper z.val o.val) (u : Strip Pp i z)
    (p : SliceFor u (T.positive o.val z i w u).toBreakingFrameFamily (fun R : ℝ ↦ -R) hδ)
    (hi : Nonempty (FramedSliceInverse (T.positive o.val z i w u).toBreakingFrameFamily
      (physicalPhaseExtension p))) :
    CoveredRay K lower upper i.val o.val true w.map u.map (w.energy + u.energy) := by
  let A := T.positive o.val z i w u
  have he := JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry D
  exact covered_ray_of_slice (T := A.toBreakingFrameFamily) (u := u) (shift := fun R : ℝ ↦ -R)
    p hω he (h.smooth.2 o.val z i w u) (h.energy.2 o.val z i w u) (h.continuous.2 o.val z i w u).2
    (h.decay.2 o.val z i w u) hi w.map _ (positive_follows (Cp z) w u A.preglue_at)
    (h.cover.2 o z i w u p)

end JainFirst.Unconditional.MovingChainMaps
