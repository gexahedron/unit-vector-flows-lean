module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
public import JainFirst.Unconditional.FixedContinuationEnergy.Calibration
public import JainFirst.Unconditional.FixedContinuationEnergy.LabelledArea
public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
import all JainFirst.LabelledThomRestriction

/-! Compare the actual area and the determinant winding of the same
two-brane polygon class. Both evaluations use the retained embeddings. -/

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

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

open ContinuationActualIndex.CompactEndGauge

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))

local notation "labels" => stripLabels low.support high.support
local notation "Xₘ" => TopCat.of Target

theorem pair_calibration [SimplyConnectedSpace (D → UnitSphere)]
    (p : Target)
    (h₀ : low.Valid (hωD).isNondegenerate) (h₁ : high.Valid (hωD).isNondegenerate)
    (l : Calibrated low) (r : Calibrated high) :
    ∃ A : PolygonClass Xₘ labels →ₗ[ℤ] ℝ, ReadsArea labels ωD A ∧
      ∀ c : (PolygonClass.boundary (X := Xₘ) labels).ker,
        A c.val = Real.pi * (compactMaslov low high h₀ h₁ c : ℝ) := by
  obtain ⟨A,hA,hdisc⟩ := exists_labelled_area (sides low high)
    (sides_support low high) (sides_valid low high h₀ h₁) (product_closed D)
  refine ⟨A,hA,closed_calibration p labels false A (compactMaslov low high h₀ h₁) ?_⟩
  intro i z
  have h : Calibrated (sides low high i) := by cases i; exact l; exact r
  rw [hdisc,compactMaslov,closedLabelledThomWinding_disc]
  exact on_label h (sides_support low high i) (sides_valid low high h₀ h₁ i) z

end JainFirst.Unconditional.FixedContinuationEnergy
