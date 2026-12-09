module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule

/-! Change the completed raw coordinate weight of one physical tube
while preserving its whole nonlinear map, traces and frame. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable (S : SpatialStripTube I (M := M) δ P)

/-- The new representative is constructed on the actual raw completion.
Every geometric field remains literally the original tube field. -/
@[expose] def reweight (r : ℝ) (hr : 0 ≤ r) : SpatialStripTube I (M := M) r P :=
  { value := (exists_growingStrip_vanishingRepresentative r hr P).choose
    value_smooth := (exists_growingStrip_vanishingRepresentative r hr P).choose_spec.1
    radius := S.radius
    radius_pos := S.radius_pos
    tube := S.tube
    compactTube := S.compactTube
    compactTube_continuous := S.compactTube_continuous
    compactTube_pullback := S.compactTube_pullback
    tube_smooth := S.tube_smooth
    tube_injective := S.tube_injective
    tube_frame := S.tube_frame
    tube_frame_symm := S.tube_frame_symm }

set_option linter.unusedSectionVars false in
theorem reweight_map_zero (r : ℝ) (hr : 0 ≤ r) : (S.reweight r hr).map 0 = S.map 0 := by
  apply ContinuousMap.ext
  intro z
  rw [(S.reweight r hr).map_zero,S.map_zero]
  rfl

/-- Varying the chosen weight changes the completed derivative norm
and its raw slots while the geometric coefficients are the same. -/
theorem reweight_pairCoefficients (r : ℝ) (hr : 0 ≤ r) (A : StripData (I := I) form)
    (z : Point) (x : E) :
    (S.reweight r hr).pairPrincipalInFrame A z x = S.pairPrincipalInFrame A z x ∧
    (S.reweight r hr).pairZerothResidualInFrame A z x = S.pairZerothResidualInFrame A z x :=
  ⟨rfl,rfl⟩

end JainFirst.NativeInterface.V2.SpatialStripTube
