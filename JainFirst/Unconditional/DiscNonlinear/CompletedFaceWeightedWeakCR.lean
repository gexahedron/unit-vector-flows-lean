module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
import all JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation

/-! Read the local weak CR equation directly from the literal weighted
paired jet slots of a completed native state. This does not require the
reference map to solve the equation or change the source chart. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.StripGluing.Sobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Pt).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Unweight only the two genuine native weak derivative slots in the
original restricted strip measure. The continuous representative is
the one already stored by the same tube. -/
theorem isWeakCauchyRiemannOn_of_weighted_pair_zero
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 ≤ δ)
    (principal : Pt → E → E →L[ℝ] E) (lower : Pt → E → E)
    (u : StripW1p δ planes 4)
    (hzero : ∀ᵐ z ∂ν,
      (u.val z).2.1 + principal z (S.fullBoundedValue u z) (u.val z).2.2 +
        Real.exp (δ*|z.1|) • lower z (S.fullBoundedValue u z) = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ principal (z.re,z.im) v)
      (fun z v ↦ -lower (z.re,z.im) v)
      (fun z ↦ S.fullBoundedValue u (z.re,z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.fullBoundedValue u)
    (coordinateWeakDerivative u) principal (fun z v ↦ -lower z v)
    (S.fullBoundedValue u).continuous.continuousOn (S.fullBoundedValue_memLp hδ u)
    (coordinateWeakDerivative_memLp hδ u) (S.fullBoundedValue_hasWeakFDeriv hδ u)
  filter_upwards [hzero] with z hz
  apply eq_neg_of_add_eq_zero_left
  have hMul : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add, show -δ * |z.1| + δ * |z.1| = 0 by ring, Real.exp_zero]
  have hs := congrArg (fun v : E ↦ Real.exp (-δ * |z.1|) • v) hz
  simpa only [coordinateWeakDerivative, smul_apply, jetDerivativeL_apply, one_smul,
    zero_smul, add_zero, zero_add, smul_add, map_smul, smul_smul, hMul, smul_zero] using hs

end JainFirst.NativeInterface.V2.SpatialStripTube

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.isWeakCauchyRiemannOn_of_weighted_pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.isWeakCauchyRiemannOn_of_weighted_pair_zero
