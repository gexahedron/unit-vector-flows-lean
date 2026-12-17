module
public import JainFirst.Unconditional.CompactChainMaps.Wind

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
public import JainFirst.Unconditional.FixedContinuationEnergy.Calibration
public import JainFirst.Unconditional.FixedContinuationEnergy.LabelledArea
public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
import all JainFirst.LabelledThomRestriction

/-! Closed classes of the actual pair of branes have even Maslov index. -/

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


theorem compact_even [SimplyConnectedSpace (D → UnitSphere)]
    (p : Target) (h₀ : low.Valid (hωD).isNondegenerate) (h₁ : high.Valid (hωD).isNondegenerate)
    (l : EvenWinding low) (r : EvenWinding high)
    (c : (PolygonClass.boundary (X := Xₘ) labels).ker) :
    Even (compactMaslov low high h₀ h₁ c) := by
  obtain ⟨z,hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := Xₘ) labels p false c.val c.property
  let d (i : Bool) : (PolygonClass.boundary (X := Xₘ) labels).ker :=
    ⟨PolygonClass.disc (X := Xₘ) labels i (z i),
      PolygonClass.boundary_disc (X := Xₘ) labels i (z i)⟩
  have hv : (∑ i, d i).val = ∑ i, (d i).val :=
    map_sum (PolygonClass.boundary (X := Xₘ) labels).ker.subtype d Finset.univ
  have he : c = ∑ i, d i := by
    apply Subtype.ext
    rw [hv]
    exact hz
  have hd (i : Bool) : Even (compactMaslov low high h₀ h₁ (d i)) := by
    dsimp only [d,compactMaslov]
    rw [closedLabelledThomWinding_disc]
    cases i
    · exact l h₀ (z false)
    exact r h₁ (z true)
  rw [he,map_sum,Fintype.sum_bool]
  exact (hd true).add (hd false)

end JainFirst.Unconditional.FixedContinuationEnergy
