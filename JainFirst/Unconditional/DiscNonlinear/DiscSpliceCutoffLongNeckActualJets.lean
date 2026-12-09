module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds

/-! Quantitative estimates on the original disc insertion in the
intermediate annulus. The physical scaled jets, not just the map,
approach the marked end. These estimates are inputs to any attempt
to compare the true W operator with a frozen neck symbol. -/

@[expose] public noncomputable section

open Complex Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Point" => ℝ × ℝ

theorem norm_discAnnulus_scaled_coordinate_fderiv_le
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hp : p ∈ Floer.closedStrip)
    (hinner : ε ≤ ‖sideCoordinate upper node p‖)
    (houter : ‖sideCoordinate upper node p‖ < 1 / 8) :
    faceSourceFactor upper node ε p * ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤
      8 * ε / ‖sideCoordinate upper node p‖ := by
  let ζ := sideCoordinate upper node p
  let r := ‖ζ‖
  let den := ζ + Complex.I * (ε : ℂ)
  have hr : 0 < r := hε.trans_le hinner
  have qim := show 0 ≤ ζ.im from sideCoordinate_mem_halfPlane upper node hp
  have hdenR : r ^ 2 ≤ ‖den‖ ^ 2 := by
    change ‖ζ‖ ^ 2 ≤ ‖den‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [den, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, one_mul, sub_zero, zero_add, add_zero]
    nlinarith [mul_nonneg qim hε.le, sq_nonneg ε]
  have hεSq : ε ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hε.le hr.le).2 hinner
  have hrad : radialRadius ε ζ ≤ 2 * r := by
    apply (sq_le_sq₀ (radialRadius_pos hε ζ).le (mul_nonneg (by norm_num) hr.le)).mp
    rw [radialRadius_sq]
    change ε ^ 2 + r ^ 2 ≤ (2 * r) ^ 2
    nlinarith only [hεSq,sq_nonneg r]
  have hD : ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ 4 * ε / r ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [fderiv_discCoordinate_core_apply upper node hε hp houter,
      norm_div, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one]
    change 2 * ε * ‖sideLinear upper v‖ / ‖den‖ ^ 2 ≤ (4 * ε / r ^ 2) * ‖v‖
    have hf := ((sideLinear upper).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_sideLinear_le upper) (norm_nonneg v))
    calc
      _ ≤ (2 * ε * (2 * ‖v‖)) / ‖den‖ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (sq_nonneg _)
      _ ≤ (2 * ε * (2 * ‖v‖)) / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenR
      _ = _ := by ring
  have ha : faceSourceFactor upper node ε p ≤ 2 * r :=
    (scaleFactor_core_le_radius hε houter.le).trans hrad
  calc
    _ ≤ 2 * r * ‖fderiv ℝ (discCoordinate upper node ε) p‖ :=
      mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ 2 * r * (4 * ε / r ^ 2) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by change 2 * r * (4 * ε / r ^ 2) = 8 * ε / r; field_simp [hr.ne']; ring

/-- The actual radial clock has a scale-independent positive Jacobian
comparison on both attaching sides. In log-polar coordinates this
also makes the conformal area density comparable on the whole annulus. -/
theorem discAnnulus_faceSourceFactor_div_radius
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hinner : ε ≤ ‖sideCoordinate upper node p‖)
    (houter : ‖sideCoordinate upper node p‖ ≤ 1 / 8) :
    1 / 2 ≤ faceSourceFactor upper node ε p / ‖sideCoordinate upper node p‖ ∧
      faceSourceFactor upper node ε p / ‖sideCoordinate upper node p‖ ≤ 2 := by
  let ζ := sideCoordinate upper node p
  let r := ‖ζ‖
  let ρ := radialRadius ε ζ
  have hr : 0 < r := hε.trans_le hinner
  have hρ : 0 ≤ ρ := (radialRadius_pos hε ζ).le
  have hρs : ρ ^ 2 = ε ^ 2 + r ^ 2 := radialRadius_sq ε ζ
  have hrρ : r ≤ ρ := (sq_le_sq₀ hr.le hρ).1 (by nlinarith [sq_nonneg ε])
  have hρr : ρ ≤ 2 * r := (sq_le_sq₀ hρ (by positivity)).1 (by
    nlinarith [(sq_le_sq₀ hε.le hr.le).2 hinner, sq_nonneg r])
  have hρ1 : ρ ≤ 1 := hρr.trans (by linarith)
  have hden : 0 < 1 + ρ := by linarith
  change 1 / 2 ≤ scaleFactor ε ζ / r ∧ scaleFactor ε ζ / r ≤ 2
  rw [scaleFactor_core hε houter]
  constructor
  · apply (le_div_iff₀ hr).2
    apply (le_div_iff₀ hden).2
    calc
      (1 / 2 * r) * (1 + ρ) ≤ (1 / 2 * r) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r := by ring
      _ ≤ ρ := hrρ
  · exact (div_le_iff₀ hr).2
      ((div_le_self hρ (by linarith)).trans hρr)

/-- On the original shrinking middle annulus, the time and both measured
coordinate jets converge at the explicit exponential rate. -/
theorem discMiddleAnnulus_exact_scaled_cutoff_jets
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R)
    (hhead : Real.exp (-R) < 1 / 8) {p : Point} (hp : p ∈ Floer.closedStrip)
    (hin : Real.exp (-2 * R) ≤ ‖sideCoordinate upper node p‖)
    (hout : ‖sideCoordinate upper node p‖ ≤ Real.exp (-R)) :
    let ε := Real.exp (-3 * R)
    |p.2 - sideTime upper| ≤ Real.exp (-R) ∧
    ‖discCoordinate upper node ε p - 1‖ ≤ 2 * Real.exp (-R) ∧
    faceSourceFactor upper node ε p *
      ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ 8 * Real.exp (-R) := by
  let ε := Real.exp (-3 * R)
  let r := ‖sideCoordinate upper node p‖
  have hε : 0 < ε := Real.exp_pos _
  have hεr : ε ≤ r := (Real.exp_le_exp.mpr (by linarith)).trans hin
  have hratio : ε / Real.exp (-2 * R) = Real.exp (-R) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  refine ⟨(abs_sub_sideTime_le_norm upper node hp).trans hout, ?_, ?_⟩
  · have hr : 0 < r := (Real.exp_pos _).trans_le hin
    have hC : ‖discCoordinate upper node ε p - 1‖ ≤ 2 * ε / r :=
      cutoffCayley_norm_sub_one_le insertionCutoff insertionCutoff_nonneg
        insertionCutoff_pos_zero hε (sideCoordinate_mem_halfPlane upper node hp)
        (norm_pos_iff.mp hr) (insertionCutoff_le_one _)
    exact hC.trans ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hin).trans_eq
      (by rw [mul_div_assoc, hratio]))
  · exact (norm_discAnnulus_scaled_coordinate_fderiv_le upper node hε hp hεr
      (hout.trans_lt hhead)).trans
      ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hin).trans_eq
        (by rw [mul_div_assoc, hratio]))

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_discAnnulus_scaled_coordinate_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_discAnnulus_scaled_coordinate_fderiv_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discMiddleAnnulus_exact_scaled_cutoff_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discMiddleAnnulus_exact_scaled_cutoff_jets

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discAnnulus_faceSourceFactor_div_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discAnnulus_faceSourceFactor_div_radius
