module

public import JainFirst.Native.StripAnalysis.DefectBounds
import all JainFirst.Native.StripAnalysis.FibreDefect
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Exact transport of the local strip coefficients

The product rule determines the zeroth-order coefficient in a new smooth
frame. Its norm and the first jet of a composed frame obey bounds in the
native product and operator norms.
-/

public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "Point" => (ℝ × ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endomorphism" => (V →L[ℝ] V)

/-- The zeroth-order term in the frame from which `G` maps into the
coordinate chart, with inverse `H`. -/
def stripPullbackZerothOrder (G H J S : Point → Endomorphism) (z : Point) : Endomorphism :=
  (H z).comp (stripFibreCRCorrection G J 0 S z)

/-- With the pulled-back coefficient, the precise product-rule defect is zero. -/
theorem stripFibreCRCorrection_pullbackZerothOrder_eq_zero
    (G H J S : Point → Endomorphism) {z : Point} (hG : RightInverse (H z) (G z)) :
    stripFibreCRCorrection G J (stripPullbackZerothOrder G H J S) S z = 0 := by
  have hg (v : V) : G z (H z v) = v := hG v
  apply ContinuousLinearMap.ext
  intro v
  simp only [stripPullbackZerothOrder, stripFibreCRCorrection, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, Pi.zero_apply, zero_apply, map_zero, sub_zero, hg]
  abel

/-- An exponentially decaying chart zeroth-order term remains exponentially
decaying after pulling back by bounded frames with decaying first jets. -/
theorem norm_stripPullbackZerothOrder_le_expDecay
    (G H J S : Point → Endomorphism) (z : Point) {B L C κ : ℝ}
    (hG : ‖G z‖ ≤ B) (hH : ‖H z‖ ≤ B) (hJ : ‖J z‖ ≤ L)
    (hS : ‖S z‖ + ‖fderiv ℝ G z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ‖stripPullbackZerothOrder G H J S z‖ ≤
      (B * (B + 1 + L) * C) * Real.exp (-κ * |z.1|) := by
  have hB : 0 ≤ B := (norm_nonneg (G z)).trans hG
  have hL : 0 ≤ L := (norm_nonneg (J z)).trans hJ
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    ((add_nonneg (norm_nonneg (S z)) (norm_nonneg (fderiv ℝ G z))).trans hS)
  have hCorr : ‖stripFibreCRCorrection G J 0 S z‖ ≤
      (B + 1 + L) * (C * Real.exp (-κ * |z.1|)) := by
    have hn := norm_stripFibreCRCorrection_le G J 0 S z
    simp only [Pi.zero_apply, ContinuousLinearMap.opNorm_zero, mul_zero, add_zero] at hn
    apply hn.trans
    have h₁ := mul_le_mul_of_nonneg_left hG (norm_nonneg (S z))
    have h₂ := mul_le_mul_of_nonneg_right hJ (norm_nonneg (fderiv ℝ G z))
    have h₃ := mul_le_mul_of_nonneg_left hS (show 0 ≤ B + 1 + L by positivity)
    nlinarith [mul_nonneg hB (norm_nonneg (fderiv ℝ G z)), mul_nonneg hL (norm_nonneg (S z)),
      norm_nonneg (S z)]
  calc
    ‖stripPullbackZerothOrder G H J S z‖ ≤ ‖H z‖ * ‖stripFibreCRCorrection G J 0 S z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * ((B + 1 + L) * (C * Real.exp (-κ * |z.1|))) :=
      mul_le_mul hH hCorr (norm_nonneg (stripFibreCRCorrection G J 0 S z)) hB
    _ = _ := by ring

/-- Product-rule bound for the derivative of a composition of fibre fields. -/
theorem norm_fderiv_stripFibre_comp_le (A B : Point → Endomorphism) {z : Point}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    ‖fderiv ℝ (fun y ↦ (A y).comp (B y)) z‖ ≤
      ‖A z‖ * ‖fderiv ℝ B z‖ + ‖B z‖ * ‖fderiv ℝ A z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [(hA.hasFDerivAt.clm_comp hB.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  calc
    _ ≤ ‖(A z).comp (fderiv ℝ B z v)‖ + ‖(fderiv ℝ A z v).comp (B z)‖ := norm_add_le _ _
    _ ≤ ‖A z‖ * (‖fderiv ℝ B z‖ * ‖v‖) + (‖fderiv ℝ A z‖ * ‖v‖) * ‖B z‖ :=
      add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ((fderiv ℝ B z).le_opNorm v) (norm_nonneg (A z))))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ A z).le_opNorm v) (norm_nonneg (B z))))
    _ = _ := by ring

end JainFirst.Native.StripAnalysis
