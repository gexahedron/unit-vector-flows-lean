module
public import JainFirst.Unconditional.CompactChainMaps.Control
public import JainFirst.Unconditional.CompactChainMaps.Residual
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailRealization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TailSliceWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityNonnegative
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.HamiltonianImageStripData
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.StripCompactnessRescaling

/-! Compare both tangent norms uniformly along the upper isotopy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology NNReal

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]

local notation "Dt" => Dart E
local notation "X" => (Dt → UnitSphere)
local notation "Y" => (Dt → Vec3)
local notation "IX" => sphereProductModel Dt
local notation "Ω" => sphereProductForm Dt
local notation "hΩ" => sphereProductForm_isSymplectic Dt
local notation "ι" => sphereProductInclusion Dt
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => (Dt → EuclideanSpace ℝ (Fin 2))


open NativeInterface.V2 Native.StripAnalysis Floer.V4.UpperTransport
  CylindricalEndData.ImageEnd.Transport
local notation "nd" => (hΩ).isNondegenerate

theorem push_control (P : StripData Ω) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ (z : X) (v : TangentSpace IX z),
      ‖tangentSpaceCastModel IX (chordFlow P 0 t z) (pushTangent P nd t z v)‖ ≤
        B * ‖tangentSpaceCastModel IX z v‖ ∧
      ‖tangentSpaceCastModel IX z v‖ ≤
        B * ‖tangentSpaceCastModel IX (chordFlow P 0 t z) (pushTangent P nd t z v)‖ := by
  obtain ⟨K,hK,b₁⟩ := flow_derivative_control P (fun _ ↦ 0) id contDiff_const contDiff_id
  obtain ⟨L,_,b₂⟩ := flow_derivative_control P id (fun _ ↦ 0) contDiff_id contDiff_const
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  intro t ht z v
  constructor
  · rw [pushTangent_apply]
    exact (b₁ t ht z v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · let e := pushTangent P nd t z
    let x := chordFlow P 0 t z
    have hv : (mfderiv IX IX (chordFlow P t 0) x (e v) : T) = v :=
      (pushTangent_symm P nd t z (e v)).symm.trans (e.symm_apply_apply v)
    have h : ‖tangentSpaceCastModel IX (chordFlow P t 0 x)
        (mfderiv IX IX (chordFlow P t 0) x (e v))‖ = ‖tangentSpaceCastModel IX z v‖ :=
      congrArg norm hv
    exact h.symm.le.trans ((b₂ t ht x (e v)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))


end JainFirst.Unconditional.CompactChainMaps
