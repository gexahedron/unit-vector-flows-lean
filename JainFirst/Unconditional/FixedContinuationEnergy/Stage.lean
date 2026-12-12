module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
public import JainFirst.Pairwise.GraphStageNativeMaslov
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts

/-! The calibration of an original stage on its actual support. -/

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

include G φ in
theorem stage_calibrated (s : Finset E) : Calibrated (nativeStageBrane s) := by
  apply calibrated_of_label (hL := nativeStageBrane_support s) (hB := nativeStageBrane_valid s)
  intro z
  exact NativeGraphStage.relativeArea_eq_pi_mul_maslov G φ s z

end JainFirst.Unconditional.FixedContinuationEnergy
