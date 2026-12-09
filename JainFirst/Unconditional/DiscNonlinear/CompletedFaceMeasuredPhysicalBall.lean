module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! Exact native region and safe source balls of the same measured
section. The continuous value is the original retained tube value.
A fixed-row bound need not be uniform in the insertion scale. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- The actual chosen chart region is precisely its original physical
value ball, not a ball in an auxiliary completed norm. -/
theorem mem_region_iff_physicalValue_norm_lt (d : X) :
    d ∈ Q.region ↔ ‖Q.physicalValue d‖ < Q.native.tube.radius := by
  change Q.sourceEquiv.symm d ∈ Q.native.chart.region ↔ _
  rw [← Q.native.region_eq,Q.native.tube.region_eq_fullBoundedValue_preimage]
  change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm d) ∈
      ball (0 : Point →ᵇ E) Q.native.tube.radius ↔ _
  rw [mem_ball_zero_iff]
  have hNorm : ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm d)‖ = ‖Q.physicalValue d‖ :=
    Q.native.tube.norm_fullBoundedValue (Q.sourceEquiv.symm d)
  rw [hNorm]

theorem norm_readValue_le_physicalValue_norm (d : X) (z : Point) :
    ‖Q.readValue d z‖ ≤ ‖Q.physicalValue d‖ :=
  ((Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm d)).norm_coe_le_norm z).trans_eq
    (Q.native.tube.norm_fullBoundedValue (Q.sourceEquiv.symm d))

/-- At the fixed row, a bound on the actual continuous value operator
places the entire closed measured source ball in the exact native
region and common physical sub-ball. A uniform C can be supplied later
without modifying the tube, chart, or measure. -/
theorem exists_closed_source_ball_in_physical_ball
    {r C : ℝ} (hr : 0 < r) (hRad : r ≤ Q.native.tube.radius)
    (hC : 0 ≤ C) (hBound : ‖Q.physicalValue‖ ≤ C) :
    ∃ ρ > (0:ℝ),
      ρ = (r/2)/(C+1) ∧
      ∀ d ∈ closedBall (0 : X) ρ,
        d ∈ Q.region ∧ ‖Q.physicalValue d‖ ≤ r/2 ∧
          ∀ z : Point, Q.readValue d z ∈ ball (0 : E) r := by
  have hC₁ : 0 < C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let ρ := (r/2)/(C+1)
  have hρ : 0 < ρ := div_pos (half_pos hr) hC₁
  refine ⟨ρ,hρ,rfl,?_⟩
  intro d hd
  have hdn : ‖d‖ ≤ ρ := mem_closedBall_zero_iff.mp hd
  have hVal : ‖Q.physicalValue d‖ ≤ r/2 := calc
    _ ≤ C*‖d‖ := Q.physicalValue.le_of_opNorm_le hBound d
    _ ≤ C*ρ := mul_le_mul_of_nonneg_left hdn hC
    _ ≤ (C+1)*ρ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le
    _ = r/2 := by
      dsimp only [ρ]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hC₁.ne']
  refine ⟨(Q.mem_region_iff_physicalValue_norm_lt d).2
    ((hVal.trans_lt (half_lt_self hr)).trans_le hRad),hVal,?_⟩
  intro z
  rw [mem_ball_zero_iff]
  exact ((Q.norm_readValue_le_physicalValue_norm d z).trans hVal).trans_lt (half_lt_self hr)

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.mem_region_iff_physicalValue_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.mem_region_iff_physicalValue_norm_lt

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.exists_closed_source_ball_in_physical_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.exists_closed_source_ball_in_physical_ball
