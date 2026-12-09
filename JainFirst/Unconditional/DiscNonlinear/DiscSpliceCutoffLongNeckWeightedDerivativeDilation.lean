module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley

/-! The actual held positive-scale source factor and Cayley dilation on
the cutoff-one core. This is a geometric bound, not a linearized
comparison or inverse estimate. -/

@[expose] public noncomputable section

open Complex Set

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)

/-- Both sides use the original measure and the same held positive
scale. The unweighted source factor satisfies a≤1 on the physical
strip, and a times the signed Cayley dilation is at most 2 on the true
cutoff-one core. No limiting or comparison assertion enters. -/
theorem markedPuncture_core_sourceFactor_and_scaledCayley_bound
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hp : p ∈ Floer.closedStrip) (hCore : ‖sideCoordinate upper node p‖ < 1 / 8) :
    let a := faceSourceFactor upper node ε p
    let dil := ‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖
    a ≤ 1 ∧ a * dil ≤ 2 := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let d := ζ.re ^ 2 + (ζ.im + ε) ^ 2
  let a := faceSourceFactor upper node ε p
  let dil := ‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hερ : ε ≤ ρ := le_radialRadius ε ζ
  have hIm : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hp
  have hR : ρ ^ 2 = ε ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [radialRadius_sq,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hdLo : ρ ^ 2 ≤ d := by
    dsimp only [d]
    nlinarith [mul_nonneg hIm hε.le]
  have hd : 0 < d := (sq_pos_of_pos hρ).trans_le hdLo
  have hA : a = ρ / (1 + ρ) := scaleFactor_core hε hCore.le
  have haρ : a ≤ ρ := by
    rw [hA]
    exact (div_le_iff₀ (show 0 < 1 + ρ by linarith)).mpr (by nlinarith [sq_nonneg ρ])
  have hdil : dil = 2 * ε / d := norm_fderiv_discCoordinate_core upper node hε hp hCore
  change a ≤ 1 ∧ a * dil ≤ 2
  refine ⟨(faceSourceFactor_bounds upper node hε p).2, ?_⟩
  calc
    _ ≤ ρ * dil := mul_le_mul_of_nonneg_right haρ (norm_nonneg _)
    _ ≤ 2 := by
      rw [hdil,← mul_div_assoc,div_le_iff₀ hd]
      nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hερ)]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_core_sourceFactor_and_scaledCayley_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_core_sourceFactor_and_scaledCayley_bound
