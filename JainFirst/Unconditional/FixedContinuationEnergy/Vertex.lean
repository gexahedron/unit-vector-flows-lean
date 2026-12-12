module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
public import JainFirst.Pairwise.NativeCylindricalFactorTrine
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Pairwise.NativeVertexAreaSupport
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! The original vertex brane and its genuine final-time image have the same calibration. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Target" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "ωD" => sphereProductForm Dt
local notation "hωD" => sphereProductForm_isSymplectic Dt
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex

open NativeCylindricalFactor NativeVertexSupport CrossBlock ContinuationWeight

include G φ in
theorem trine_calibrated
    (β : SmoothEmbedding (nativeVertexModel V) Iₛ ∞ (V → TrineLevel) Target) :
    Calibrated (factorBrane β) := by
  intro hB z
  have hv : mpullback (nativeVertexModel V) Iₛ β (sphereProductForm (Dart E)).val = 0 :=
    mpullback_eq_zero_of_isLagrangianMap (hωD).isNondegenerate hB.2.1.isLagrangianMap
  let h := exists_sphereProductBraneDeterminantSquareSection (factorBrane β) hB
  exact trineProduct_area_eq_winding G φ β hv h.choose h.choose_spec.1
    (fun p ↦ ne_zero_of_mem_determinantSquareRay (h.choose_spec.2 p)) z

theorem vertex_calibrated : Calibrated Vertex := by
  exact trine_calibrated G φ (SmoothEmbedding.ofIsSmoothEmbedding
    (vertexBraneParam G φ) (nativeVertexParam_isLagrangianEmbedding G φ).isSmoothEmbedding)

theorem final_calibrated (P : StripData ωD) :
    Calibrated (chordFinalLowerBrane P Vertex) := by
  exact trine_calibrated G φ (SmoothEmbedding.ofIsSmoothEmbedding
    (chordFlow P 0 1 ∘ vertexBraneParam G φ)
    (chordFlowForward_lagrangianEmbedding P hωD
      (nativeVertexParam_isLagrangianEmbedding G φ) 1).isSmoothEmbedding)

end JainFirst.Unconditional.FixedContinuationEnergy
