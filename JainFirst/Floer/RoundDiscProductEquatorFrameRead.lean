module

public import JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The actual nonlinear constant sphere state map, its exact variation, and
its physical CR section on the genuine represented smooth core. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundDiscEquatorNativeEquiv (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "V" => roundDiscEquatorNativeValue
local notation "t" => roundDiscEquatorPhysicalFibre
local notation "fr" => roundDiscEquatorNativeFrame
local notation "u" => roundDiscEquatorNativeMap

/-- The selected original native frame agrees with the exact finite fibre frame. -/
theorem roundDiscEquatorNativeFrame_read (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (z : K)
    (w : TangentSpace (𝓡 2) (u hq a x z)) :
    fr hq a x z w = roundDiscEquatorFrameAt a (V hq x z) (roundDiscEquatorNativeValue_lt hq hx z) (w : F) := by
  rw [roundDiscEquatorNativeFrame, dite_eq_left z.property, dite_eq_left (roundDiscEquatorNativeValue_lt hq hx z)]
  rfl


end JainFirst.NativeInterface.V2
