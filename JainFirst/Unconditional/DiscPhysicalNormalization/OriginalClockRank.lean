module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockRank
public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscRegularCore

/-!
# Rank somewhere in every original physical clock window

Nonconstancy of the literal marked representative supplies an immersed
disc point in each nonempty open insertion window.  Its two true physical
clocks are independent in the unchanged native fibre.  This works for
every positive scale, including scale-dependent rescaled windows.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  (node ε : ℝ) (hε : 0 < ε)
  (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  (hTube : S.compactTube = trineSpatialCompactTube (TrineFace.preglue b node hε)
    (R.transport node ε hε))

include hTube

/-- Every nonempty open physical window in the original insertion core
contains a point at which the two original native clocks have rank two. -/
theorem exists_discClockOperator_injective_mem_open_core
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty)
    (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate side node p‖ < 1 / 8) :
    ∃ p ∈ U, Injective (discClockOperator R ((node, ε), p)) := by
  obtain ⟨q, hq, hp, hcore, hRank⟩ :=
    exists_trineFibreDisc_immersed_in_core b node hε U hU hne hStrip hCore
  exact ⟨rescaledPoint side node ε q, hp,
    discClockOperator_injective_at_regular_core R node ε hε S hTube hεL hπ q hq hcore hRank⟩

/-- The two actual field columns, with their geometric meaning unchanged,
are linearly independent somewhere in every nonempty open core window. -/
theorem exists_discClockFields_independent_mem_open_core
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty)
    (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate side node p‖ < 1 / 8) :
    ∃ p ∈ U, Injective (fun u : ℝ × ℝ ↦
      u.1 • discClockField R 0 ((node, ε), p) +
        u.2 • discClockField R 1 ((node, ε), p)) := by
  obtain ⟨p, hp, hRank⟩ := exists_discClockOperator_injective_mem_open_core R node ε hε
    S hTube hεL hπ U hU hne hStrip hCore
  refine ⟨p, hp, ?_⟩
  intro u v huv
  apply hRank
  simpa only [discClockOperator_apply] using huv

end JainFirst.Unconditional.DiscPhysicalNormalization
