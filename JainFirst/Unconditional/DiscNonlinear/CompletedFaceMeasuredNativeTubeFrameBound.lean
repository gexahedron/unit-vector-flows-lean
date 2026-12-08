module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! Transfer a certified norm bound of the literal same native tube
frame to the retained measured regional frame, without selecting or
transporting any geometric data. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

theorem norm_frame_le_of_exact_native_tube
    {p : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ p)
    (hp : Q.native.chart.planes = p) (hS : HEq Q.native.tube S)
    (C : ℝ)
    (hFrame : ∀ b ∈ S.region, ∀ z ∈ closedStrip,
      ∀ w : TangentSpace I (stripMap (S.map b) z),
        ‖S.frame b z w‖ ≤ C*‖tangentSpaceCastModel I (stripMap (S.map b) z) w‖ ∧
        ‖tangentSpaceCastModel I (stripMap (S.map b) z) w‖ ≤ C*‖S.frame b z w‖)
    {d : X} (hd : d ∈ Q.region) {z : Point} (hz : z ∈ closedStrip)
    (w : TangentSpace I (stripMap (Q.map d) z)) :
    ‖Q.frame d z w‖ ≤ C*‖tangentSpaceCastModel I (stripMap (Q.map d) z) w‖ ∧
      ‖tangentSpaceCastModel I (stripMap (Q.map d) z) w‖ ≤ C*‖Q.frame d z w‖ := by
  subst p
  have hSE : Q.native.tube = S := eq_of_heq hS
  subst S
  let b := Q.sourceEquiv.symm d
  have hreg : b ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hd
  have h := hFrame b hreg z hz (show E from w)
  have hF : Q.native.tube.frame b z (show E from w) = Q.frame d z w :=
    Q.native.frame_eq b z (show E from w)
  rw [hF] at h
  exact h

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_frame_le_of_exact_native_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_frame_le_of_exact_native_tube
