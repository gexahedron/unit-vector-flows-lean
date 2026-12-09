module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedFixedScaleCompletion

/-! The inverse of the actual marked source encoding has a one-sided norm
bound independent of the positive scale in (0,1]. It transports the old
physical value reader of the same original Q, not a right inverse of its
linearized equation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 NativeDiscFacePreglue TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly forget the extra marked weight on the same closed source
completion. The reverse, old-to-marked, estimate is not asserted. -/
theorem norm_markedInsertionSourceEquiv_symm_le_two
    (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E)
    (b : MarkedInsertionW1p side node ε δ planes) :
    ‖(markedInsertionSourceEquiv side node hε δ planes).symm b‖ ≤ 2 * ‖b‖ := by
  let U := markedInsertionSourceEquiv side node hε δ planes
  let a := U.symm b
  have ha : U a = b := U.apply_symm_apply b
  have h4 : (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 := by norm_num
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hden : 0 < ε + 2 := by linarith
  have hi : (4 : ℝ)⁻¹ ≤ (ε + 2)⁻¹ :=
    (inv_le_inv₀ h4pos hden).2 (by linarith)
  have hlo (p : Point) : (1 / 2 : ℝ) ≤ markedInsertionWeight side node ε p := by
    calc
      (1 / 2 : ℝ) = Real.sqrt ((4 : ℝ)⁻¹) := by
        rw [h4, Real.sqrt_sq (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)]
      _ ≤ Real.sqrt ((ε + 2)⁻¹) := Real.sqrt_le_sqrt hi
      _ ≤ _ := (markedInsertionWeight_bounds side node hε p).1
  have hRead := markedInsertionSourceEquiv_ae side node hε δ planes a
  change ((U a).val : Point → E × E × E) =ᵐ[ν] fun p ↦
    markedInsertionWeight side node ε p • a.val p at hRead
  rw [ha] at hRead
  have hAE : ∀ᵐ p ∂ν, ‖a.val p‖ ≤ (2 : ℝ) * ‖b.val p‖ := by
    filter_upwards [hRead] with p hp
    have hw : 0 ≤ markedInsertionWeight side node ε p :=
      le_trans (by norm_num) (hlo p)
    have h := mul_le_mul_of_nonneg_right (hlo p) (norm_nonneg (a.val p))
    have hb : ‖b.val p‖ = markedInsertionWeight side node ε p * ‖a.val p‖ := by
      rw [hp, norm_smul, Real.norm_of_nonneg hw]
    rw [hb]
    linarith only [h]
  change ‖a.val‖ ≤ 2 * ‖b.val‖
  exact Lp.norm_le_mul_norm_of_ae_le_mul hAE

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

/-- The exact value reader in the actual marked remainder has norm at most
twice the old reader's bound, for the same retained datum and trace planes. -/
theorem norm_markedInsertionPhysicalValue_le_two_mul
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
    {C : ℝ} (hε₁ : ε ≤ 1) (hOld : ‖Q.physicalValue‖ ≤ C) :
    let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
    ‖Q.physicalValue.comp U.symm.toContinuousLinearMap‖ ≤ 2 * C := by
  let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
  have hC : 0 ≤ C := (norm_nonneg Q.physicalValue).trans hOld
  change ‖Q.physicalValue.comp U.symm.toContinuousLinearMap‖ ≤ 2 * C
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hC)
  intro b
  change ‖Q.physicalValue (U.symm b)‖ ≤ (2 * C) * ‖b‖
  calc
    _ ≤ C * ‖U.symm b‖ := Q.physicalValue.le_of_opNorm_le hOld _
    _ ≤ C * (2 * ‖b‖) := mul_le_mul_of_nonneg_left
      (norm_markedInsertionSourceEquiv_symm_le_two
        side node Q.scale_pos hε₁ δ Q.native.chart.planes b) hC
    _ = _ := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionSourceEquiv_symm_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionSourceEquiv_symm_le_two

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionPhysicalValue_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionPhysicalValue_le_two_mul
