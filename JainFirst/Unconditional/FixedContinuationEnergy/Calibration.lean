module

public import JainFirst.Unconditional.FixedContinuationEnergy.Bound
import all JainFirst.StripCompactnessRelativeCyclesCore
import all JainFirst.LabelledThomRestriction

/-! Common monotonicity on each brane gives the same calibration on the
closed labelled difference. The argument uses the entire closed class. -/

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

variable {M O : Type} [TopologicalSpace M] [Fintype O]

local notation "Xₘ" => TopCat.of M

theorem closed_calibration [SimplyConnectedSpace M] (p : M) (L : O → Set M) (a : O)
    (A : PolygonClass Xₘ L →ₗ[ℤ] ℝ)
    (μ : (PolygonClass.boundary (X := Xₘ) L).ker →+ ℤ)
    (h : ∀ i (z : DiscClass (M := M) (L i)), A (PolygonClass.disc (X := Xₘ) L i z) =
      Real.pi * (μ ⟨PolygonClass.disc (X := Xₘ) L i z,
        PolygonClass.boundary_disc (X := Xₘ) L i z⟩ : ℝ))
    (c : (PolygonClass.boundary (X := Xₘ) L).ker) :
    A c.val = Real.pi * (μ c : ℝ) := by
  obtain ⟨z,hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := Xₘ) L p a c.val c.property
  let d (i : O) : (PolygonClass.boundary (X := Xₘ) L).ker :=
    ⟨PolygonClass.disc (X := Xₘ) L i (z i), PolygonClass.boundary_disc (X := Xₘ) L i (z i)⟩
  have hv : (∑ i, d i).val = ∑ i, (d i).val :=
    map_sum (PolygonClass.boundary (X := Xₘ) L).ker.subtype d Finset.univ
  have he : c = ∑ i, d i := by
    apply Subtype.ext
    rw [hv]
    exact hz
  rw [he, hv, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i (z i)

end JainFirst.Unconditional.FixedContinuationEnergy
