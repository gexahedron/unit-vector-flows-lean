module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Validation.CompositionFixedPrincipal
import all JainFirst.Validation.CompositionAugmentedCoefficients
public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Validation.CompositionRestoredRows

/-! The extra coefficient clocks leave the actual vertical derivative of the held moving tube unchanged. -/

@[expose] public noncomputable section

open Filter Function Manifold Module Matrix MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.MovingCompositionCoverage

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
  (exists_uniformCompactNativeTube_natural FullFibreReadoutNatural)
open JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Validation.CompositionFixedPrincipal
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionCommonCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 11000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (F × (Pt →L[ℝ] F))
local notation "Matrices" => (Bool ⊕ D → M3)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingCoverageCentreBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingCoverageCentreJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW)

open JainFirst.Unconditional.ContinuationNearbyCoordinates

theorem composition_actual_frame {A : FixedCoefficients incl F}
    (N : CompositionReadoutWitness W A) :
    ∀ f ∈ A.featureSet, ∃ y : Target, A.readout (f, 0) = incl y ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace Model y,
        fiberDerivative A.readout (f, 0) =
          (mfderiv Model 𝓘(ℝ, Ambient) incl y).comp e.toContinuousLinearMap := by
  intro f hf
  obtain ⟨x, hx, e, he⟩ := N.base_actual f hf
  have hc : N.baseReadout (f.2.2.2, 0) = incl x := (N.zero f hf).2.trans hx.symm
  have hd : fiberDerivative N.baseReadout (f.2.2.2, 0) =
      (mfderiv Model 𝓘(ℝ, Ambient) incl x).comp e.toContinuousLinearMap := by
    rw [(N.zero f hf).1]
    exact ContinuousLinearMap.ext he
  let f' : ((ℝ × ℝ) × (ℝ × Base)) := (f.1.1, f.2.2)
  obtain ⟨y, hy, e', he'⟩ :=
    continuationPhysicalReadout_actual_frame W N.baseReadout N.smooth f' x hc e hd
  rw [N.readout_eq]
  refine ⟨y, hy, e', ?_⟩
  rw [← he']
  let g : Fibre → Ambient := fun u ↦ augmentedReadout W N.baseReadout (f, u)
  have h₁ : HasFDerivAt g (fiberDerivative (augmentedReadout W N.baseReadout) (f, 0)) 0 :=
    hasFDerivAt_fiberDerivative _ ((contDiff_augmentedReadout W N.smooth).differentiable
      (by simp) (f, 0))
  have h₂ : HasFDerivAt g (fiberDerivative (continuationPhysicalReadout W N.baseReadout) (f', 0)) 0 :=
    hasFDerivAt_fiberDerivative _ ((contDiff_continuationPhysicalReadout W N.smooth).differentiable
      (by simp) (f', 0))
  exact h₁.unique h₂

end JainFirst.Unconditional.MovingCompositionCoverage
