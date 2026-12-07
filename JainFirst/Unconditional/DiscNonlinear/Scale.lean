module

public import JainFirst.Unconditional.DiscResidual.Coordinate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# An actual scale for the marked-disc insertion

For the same cutoff `insertionCutoff` and side coordinate of the published
preglue, put

`a ε ζ = 1 - insertionCutoff ζ / (1 + sqrt (ε² + ‖ζ‖²))`.

This is positive and smooth for every positive scale, at most one, and exactly
one outside the original insertion region. The original insertion has one
uniform first-derivative bound in the source frame `a ∂s, a ∂t`, simultaneously
for both edges, every node and `0 < ε ≤ 1`. The corresponding conformal density
is `a⁻²`; its fourth-power target integrand is bounded by the ordinary target
integrand.

The longitudinal derivative in the original unscaled source frame is exactly `2 / ε` at
the attaching node and has no bound uniform in `ε`. This rules out directly
applying a theorem whose premise is a uniformly bounded raw first jet. It
does not rule out a nonlinear estimate obtained by additional cancellations.

This file does not construct the nonlinear chart, its remainder estimate,
a uniformly bounded inverse, a Sobolev comparison, or a disc correction.
-/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The positive regularization of the distance from the original node. -/
def radialRadius (ε : ℝ) (ζ : ℂ) : ℝ :=
  Real.sqrt (ε ^ 2 + ‖ζ‖ ^ 2)

/-- A source-frame factor using the original insertion cutoff. -/
def scaleFactor (ε : ℝ) (ζ : ℂ) : ℝ :=
  1 - insertionCutoff ζ / (1 + radialRadius ε ζ)

/-- The volume density of the conformal source frame `a ∂s, a ∂t`. -/
def conformalDensity (ε : ℝ) (ζ : ℂ) : ℝ :=
  (scaleFactor ε ζ)⁻¹ ^ 2

theorem radialRadius_pos {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    0 < radialRadius ε ζ := by
  apply Real.sqrt_pos.2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)

theorem radialRadius_sq (ε : ℝ) (ζ : ℂ) :
    radialRadius ε ζ ^ 2 = ε ^ 2 + ‖ζ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem le_radialRadius (ε : ℝ) (ζ : ℂ) :
    ε ≤ radialRadius ε ζ := by
  have hr : 0 ≤ radialRadius ε ζ := Real.sqrt_nonneg _
  have hs := radialRadius_sq ε ζ
  nlinarith [sq_nonneg ‖ζ‖]

theorem contDiff_radialRadius {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (radialRadius ε) := by
  apply (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
  intro ζ
  have : 0 < ε ^ 2 + ‖ζ‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _)
  exact this.ne'

theorem scaleFactor_pos {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    0 < scaleFactor ε ζ := by
  have hr := radialRadius_pos hε ζ
  have hdiv : insertionCutoff ζ / (1 + radialRadius ε ζ) < 1 := by
    apply (div_lt_one (by linarith)).2
    linarith [insertionCutoff_le_one ζ]
  exact sub_pos.2 hdiv

theorem scaleFactor_le_one (ε : ℝ) (ζ : ℂ) :
    scaleFactor ε ζ ≤ 1 := by
  have hr : 0 ≤ radialRadius ε ζ := Real.sqrt_nonneg _
  exact sub_le_self _ (div_nonneg (insertionCutoff_nonneg ζ) (by linarith))

theorem contDiff_scaleFactor {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (scaleFactor ε) := by
  apply contDiff_const.sub
    (insertionCutoff_contDiff.div (contDiff_const.add (contDiff_radialRadius hε)) _)
  intro ζ
  linarith [radialRadius_pos hε ζ]

theorem conformalDensity_pos {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    0 < conformalDensity ε ζ :=
  sq_pos_of_pos (inv_pos.mpr (scaleFactor_pos hε ζ))

theorem contDiff_conformalDensity {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (conformalDensity ε) :=
  ((contDiff_scaleFactor hε).inv (fun ζ ↦ (scaleFactor_pos hε ζ).ne')).pow 2

/-- The physical source frame and density are unchanged outside the same
insertion region as the preglue. -/
theorem scaleFactor_eq_one {ζ : ℂ} (hζ : 1 / 4 ≤ ‖ζ‖) (ε : ℝ) :
    scaleFactor ε ζ = 1 := by
  simp [scaleFactor, insertionCutoff_eq_zero hζ]

theorem conformalDensity_eq_one {ζ : ℂ} (hζ : 1 / 4 ≤ ‖ζ‖) (ε : ℝ) :
    conformalDensity ε ζ = 1 := by
  simp [conformalDensity, scaleFactor_eq_one hζ ε]

theorem scaleFactor_core {ε : ℝ} (hε : 0 < ε) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1 / 8) :
    scaleFactor ε ζ = radialRadius ε ζ / (1 + radialRadius ε ζ) := by
  unfold scaleFactor
  rw [insertionCutoff_one hζ]
  have hden : 1 + radialRadius ε ζ ≠ 0 := by
    linarith [radialRadius_pos hε ζ]
  field_simp [hden]
  ring

theorem scaleFactor_core_le_radius {ε : ℝ} (hε : 0 < ε) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1 / 8) :
    scaleFactor ε ζ ≤ radialRadius ε ζ := by
  rw [scaleFactor_core hε hζ]
  have hr := (radialRadius_pos hε ζ).le
  exact div_le_self hr (by linarith)

/-- Exact scale at the retained node. -/
theorem scaleFactor_zero {ε : ℝ} (hε : 0 < ε) :
    scaleFactor ε 0 = ε / (1 + ε) := by
  rw [scaleFactor_core hε (by norm_num)]
  simp [radialRadius, Real.sqrt_sq_eq_abs, abs_of_pos hε]

private theorem core_scaled_ratio_le {ε : ℝ} (hε : 0 < ε) {ζ : ℂ}
    (hhalf : 0 ≤ ζ.im) (hcore : ‖ζ‖ ≤ 1 / 8) :
    scaleFactor ε ζ * (2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2)) ≤ 2 := by
  let r := radialRadius ε ζ
  let D := ζ.re ^ 2 + (ζ.im + ε) ^ 2
  have hr : 0 < r := radialRadius_pos hε ζ
  have hεr : ε ≤ r := le_radialRadius ε ζ
  have hrsq : r ^ 2 = ε ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) := by
    have h := radialRadius_sq ε ζ
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    dsimp only [r]
    nlinarith only [h]
  have hD : 0 < D := by
    dsimp only [D]
    exact add_pos_of_nonneg_of_pos (sq_nonneg ζ.re)
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos hhalf hε))
  have hrrD : r ^ 2 ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hhalf hε.le]
  have herD : ε * r ≤ D := by
    have := mul_le_mul_of_nonneg_right hεr hr.le
    nlinarith
  calc
    scaleFactor ε ζ * (2 * ε / D)
        ≤ r * (2 * ε / D) :=
      mul_le_mul_of_nonneg_right (scaleFactor_core_le_radius hε hcore) (by positivity)
    _ ≤ 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hD).2
      nlinarith

private theorem opNorm_le_two_first (D : (ℝ × ℝ) →L[ℝ] ℂ)
    (hCR : D (0, 1) = Complex.I * D (1, 0)) :
    ‖D‖ ≤ 2 * ‖D (1, 0)‖ := by
  apply D.opNorm_le_bound (by positivity)
  intro w
  have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
  have hread : D w = w.1 • D (1, 0) + w.2 • D (0, 1) := by
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
  have hnorm : ‖D (0, 1)‖ = ‖D (1, 0)‖ := by
    rw [hCR, norm_mul, Complex.norm_I, one_mul]
  calc
    ‖D w‖ ≤ ‖w.1 • D (1, 0)‖ + ‖w.2 • D (0, 1)‖ := by
      rw [hread]
      exact norm_add_le _ _
    _ = ‖w.1‖ * ‖D (1, 0)‖ + ‖w.2‖ * ‖D (1, 0)‖ := by
      rw [norm_smul, norm_smul, hnorm]
    _ ≤ ‖w‖ * ‖D (1, 0)‖ + ‖w‖ * ‖D (1, 0)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
    _ = 2 * ‖D (1, 0)‖ * ‖w‖ := by ring

/-- Uniform rescaled derivative on the original insertion core, including
its attaching boundary. The constant uses the product norm on `ℝ × ℝ`. -/
theorem scaleFactor_mul_fderiv_core_le (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ JainFirst.Floer.closedStrip)
    (hcore : ‖sideCoordinate upper node p‖ < 1 / 8) :
    scaleFactor ε (sideCoordinate upper node p) *
      ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ 4 := by
  have ha := (scaleFactor_pos hε (sideCoordinate upper node p)).le
  have hdir : scaleFactor ε (sideCoordinate upper node p) *
      ‖fderiv ℝ (discCoordinate upper node ε) p (1, 0)‖ ≤ 2 := by
    rw [norm_fderiv_discCoordinate_core upper node hε hp hcore]
    exact core_scaled_ratio_le hε (sideCoordinate_mem_halfPlane upper node hp) hcore.le
  have hop := opNorm_le_two_first (fderiv ℝ (discCoordinate upper node ε) p)
    (fderiv_discCoordinate_core_cauchyRiemann upper node hε hp hcore)
  have := mul_le_mul_of_nonneg_left hop ha
  nlinarith

/-- One bound, before the edge, node and scale, controls the derivative of
exactly the published insertion in the explicitly rescaled source frame. -/
theorem exists_scaleFactor_mul_fderiv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (upper : Bool) (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ p ∈ JainFirst.Floer.closedStrip,
        scaleFactor ε (sideCoordinate upper node p) *
          ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ C := by
  obtain ⟨c, hc, htransition⟩ := exists_fderiv_discCoordinate_transition_bound
  refine ⟨max 4 c, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro upper node ε hε hε1 p hp
  by_cases hcore : ‖sideCoordinate upper node p‖ < 1 / 8
  · exact (scaleFactor_mul_fderiv_core_le upper node hε hp hcore).trans (le_max_left _ _)
  · have hfar := (htransition upper node ε hε hε1 p hp (le_of_not_gt hcore)).1
    calc
      scaleFactor ε (sideCoordinate upper node p) *
          ‖fderiv ℝ (discCoordinate upper node ε) p‖
          ≤ ‖fderiv ℝ (discCoordinate upper node ε) p‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (scaleFactor_le_one _ _)
      _ ≤ c * ε := hfar
      _ ≤ c := mul_le_of_le_one_right hc hε1
      _ ≤ max 4 c := le_max_right _ _

/-- The fourth-power residual integrand in the conformal source metric is
exactly `a²` times the original integrand. -/
theorem conformal_fourthPower_eq {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) (r : ℝ) :
    (scaleFactor ε ζ * r) ^ 4 * conformalDensity ε ζ =
      scaleFactor ε ζ ^ 2 * r ^ 4 := by
  unfold conformalDensity
  field_simp [(scaleFactor_pos hε ζ).ne']

/-- Consequently the new fourth-power target density is dominated by the
original one, so an existing nonnegative residual majorant is retained. -/
theorem conformal_fourthPower_le {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) (r : ℝ) :
    (scaleFactor ε ζ * r) ^ 4 * conformalDensity ε ζ ≤ r ^ 4 := by
  rw [conformal_fourthPower_eq hε]
  have ha := scaleFactor_pos hε ζ
  have ha1 := scaleFactor_le_one ε ζ
  have hsq : scaleFactor ε ζ ^ 2 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_left (by positivity) hsq

/-- The longitudinal derivative at the original attaching node is exactly `2 / ε` in
the original physical source coordinate, on either boundary. -/
theorem norm_fderiv_discCoordinate_at_node (upper : Bool) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ‖fderiv ℝ (discCoordinate upper node ε) (node, sideTime upper) (1, 0)‖ = 2 / ε := by
  have hnode : (node, sideTime upper) ∈ JainFirst.Floer.closedStrip := by
    cases upper <;> norm_num [JainFirst.Floer.closedStrip, sideTime]
  have hcoord : sideCoordinate upper node (node, sideTime upper) = 0 := by
    cases upper <;> simp [sideCoordinate, sideTime]
  rw [norm_fderiv_discCoordinate_core upper node hε hnode (by rw [hcoord]; norm_num), hcoord]
  simp only [Complex.zero_re, Complex.zero_im, zero_add]
  field_simp [hε.ne']
  ring

/-- Every proposed bound fails at the same original node, for some scale
in the required interval `(0,1]`. -/
theorem exists_node_derivative_gt (upper : Bool) (node C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      C < ‖fderiv ℝ (discCoordinate upper node ε) (node, sideTime upper) (1, 0)‖ := by
  let ε := 1 / (|C| + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    exact (div_le_one (by positivity)).2 (by linarith [abs_nonneg C])
  refine ⟨ε, hε, hε1, ?_⟩
  rw [norm_fderiv_discCoordinate_at_node upper node hε]
  dsimp only [ε]
  rw [div_div_eq_mul_div, div_one]
  nlinarith [le_abs_self C, abs_nonneg C]

/-- A raw first-jet compactness hypothesis uniform in the gluing scale is
false for the original insertion; using it needs an explicit norm change. -/
theorem not_uniform_fderiv_discCoordinate (upper : Bool) (node : ℝ) :
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ p ∈ JainFirst.Floer.closedStrip,
        ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨ε, hε, hε1, hgt⟩ := exists_node_derivative_gt upper node C
  have hp : (node, sideTime upper) ∈ JainFirst.Floer.closedStrip := by
    cases upper <;> norm_num [JainFirst.Floer.closedStrip, sideTime]
  have hdir := (fderiv ℝ (discCoordinate upper node ε) (node, sideTime upper)).le_opNorm (1, 0)
  have hu : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp
  rw [hu, mul_one] at hdir
  exact (not_lt_of_ge (hdir.trans (hC ε hε hε1 _ hp))) hgt

end JainFirst.Unconditional.DiscNonlinear
