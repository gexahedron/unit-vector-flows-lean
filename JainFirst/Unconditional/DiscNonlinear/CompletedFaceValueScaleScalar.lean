module

public import JainFirst.Unconditional.DiscNonlinear.Scale
public import JainFirst.Unconditional.DiscResidual.Coordinate
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Calculus.MeanValue

/-! The original source factor is uniformly Lipschitz before the
regularizing scale, even though its inverse is not. This supplies the
local comparability needed at the physical radius. -/

@[expose] public noncomputable section

open Metric Set
open scoped NNReal

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The regularized radius is the ℓ² product norm with fixed first
coordinate and so is globally 1-Lipschitz, uniformly in ε. -/
theorem faceRadialRadius_abs_sub_le (ε : ℝ) (z w : ℂ) :
    |radialRadius ε z - radialRadius ε w| ≤ ‖z-w‖ := by
  let r (q : ℂ) := WithLp.toLp 2 (ε,q)
  have hr (q : ℂ) : ‖r q‖ = radialRadius ε q := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [r,radialRadius,Real.norm_eq_abs,sq_abs]
  have hd : dist (r z) (r w) = ‖z-w‖ := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp [r,dist_eq_norm]
  calc
    |radialRadius ε z - radialRadius ε w| = |‖r z‖ - ‖r w‖|  := by rw [hr z,hr w]
    _ ≤ ‖r z - r w‖ := abs_norm_sub_norm_le _ _
    _ = ‖z-w‖ := by rwa [← dist_eq_norm]

private theorem inv_one_add_abs_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(1+x)⁻¹ - (1+y)⁻¹| ≤ |x-y| := by
  have hx' : 0 < 1+x := by linarith
  have hy' : 0 < 1+y := by linarith
  have he : (1+x)⁻¹ - (1+y)⁻¹ = (y-x)/((1+x)*(1+y)) := by
    field_simp [hx'.ne',hy'.ne']; ring
  rw [he,abs_div,abs_sub_comm y x,abs_of_pos (mul_pos hx' hy')]
  exact div_le_self (abs_nonneg _) (by nlinarith [mul_nonneg hx hy])

theorem exists_faceScaleFactor_uniform_abs_sub_le :
    ∃ L ≥ (0:ℝ), ∀ (ε : ℝ) (z w : ℂ),
      |scaleFactor ε z-scaleFactor ε w| ≤ L * ‖z-w‖ := by
  obtain ⟨L,hL,hD⟩ := exists_norm_fderiv_insertionCutoff_le
  let Lnn : ℝ≥0 := ⟨L,hL⟩
  have hLip : LipschitzWith Lnn insertionCutoff :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (insertionCutoff_contDiff.differentiable (by simp))
      (fun z ↦ by
        have hz : (‖fderiv ℝ insertionCutoff z‖₊ : ℝ) ≤ (Lnn : ℝ) := hD z
        exact_mod_cast hz)
  refine ⟨L+1,by linarith,?_⟩
  intro ε z w
  let q (v : ℂ) := (1+radialRadius ε v)⁻¹
  have hR (v : ℂ) : 0 ≤ radialRadius ε v := Real.sqrt_nonneg _
  have hq₀ (v : ℂ) : 0 ≤ q v := by
    change 0 ≤ (1+radialRadius ε v)⁻¹
    apply inv_nonneg.mpr
    linarith [hR v]
  have hq₁ (v : ℂ) : q v ≤ 1 := by
    change (1+radialRadius ε v)⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_one (by linarith [hR v])).2 (by linarith [hR v])
  have hq : |q z-q w| ≤ ‖z-w‖ :=
    (inv_one_add_abs_sub_le (hR z) (hR w)).trans (faceRadialRadius_abs_sub_le ε z w)
  have hc : |insertionCutoff z-insertionCutoff w| ≤ L*‖z-w‖ := by
    have hh := hLip.dist_le_mul z w
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact hh
  have hh :
      scaleFactor ε z-scaleFactor ε w = -(insertionCutoff z*q z-insertionCutoff w*q w) := by
    simp only [scaleFactor,div_eq_mul_inv,q]
    ring
  calc
    |scaleFactor ε z-scaleFactor ε w| =
        |insertionCutoff z*(q z-q w)+(insertionCutoff z-insertionCutoff w)*q w| := by
      rw [hh,abs_neg]
      congr 1
      ring
    _ ≤ |insertionCutoff z*(q z-q w)| + |(insertionCutoff z-insertionCutoff w)*q w| := abs_add_le _ _
    _ ≤ |q z-q w| + |insertionCutoff z-insertionCutoff w| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (insertionCutoff_nonneg z),abs_of_nonneg (hq₀ w)]
      calc
        insertionCutoff z* |q z-q w| + |insertionCutoff z-insertionCutoff w| *q w
            ≤ 1* |q z-q w| + |insertionCutoff z-insertionCutoff w| *1 :=
          add_le_add (mul_le_mul_of_nonneg_right (insertionCutoff_le_one z) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hq₁ w) (abs_nonneg _))
        _ = _ := by simp
    _ ≤ ‖z-w‖+L*‖z-w‖ := add_le_add hq hc
    _ = (L+1)*‖z-w‖ := by ring

/-- info: 'JainFirst.Unconditional.DiscNonlinear.faceRadialRadius_abs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceRadialRadius_abs_sub_le
/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_faceScaleFactor_uniform_abs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_faceScaleFactor_uniform_abs_sub_le

end JainFirst.Unconditional.DiscNonlinear
