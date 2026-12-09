module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

/-- The explicit rotated graph shear has symplectic Jacobian one,
for either sign and for every derivative of the rounded absolute value. -/
theorem graph_chart_area (σ d : ℝ) :
    ((1 - σ * d) / Real.sqrt 2) * (1 / Real.sqrt 2) -
      (-1 / Real.sqrt 2) * ((1 + σ * d) / Real.sqrt 2) = 1 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

/-- The collar projection is increasing at fixed q.  Here r=q/F(t),
so taking |q| less than half the positive lower bound of F gives hr. -/
theorem collar_projection_positive {r t f d : ℝ}
    (hf : 0 < f) (ht : |t| ≤ f) (hd : |d| ≤ 1) (hr : r ^ 2 < 1 / 4) :
    0 < 1 - r ^ 2 + r ^ 2 * t * d / f := by
  have htd : |t * d| ≤ f := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg t)).trans (by simpa using ht)
  have hq : -(1 : ℝ) ≤ t * d / f := by
    apply (le_div_iff₀ hf).2
    simpa using (abs_le.mp htd).1
  have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg r)
  have he : r ^ 2 * t * d / f = r ^ 2 * (t * d / f) := by ring
  rw [he]
  nlinarith

/-- Radial coefficient of dΦ = p dq + η dt in the displayed handle
coordinates. g denotes F(t_new), and s=√(1-r²). -/
theorem primitive_radial_coefficient (σ r t f g s : ℝ)
    (hσ : σ ^ 2 = 1) (hs : s ≠ 0) :
    (-r * t) * f + (σ * s * f - σ * g) * (-σ * r * t / s) =
      -2 * r * t * f - σ * g * (-σ * r * t / s) := by
  field_simp
  linear_combination -(r * t * f * s) * hσ

/-- Longitudinal coefficient of the same identity; d denotes F'(t_old). -/
theorem primitive_longitudinal_coefficient (σ r t f g s d : ℝ)
    (hσ : σ ^ 2 = 1) (hs : s ^ 2 + r ^ 2 = 1) :
    (-r * t) * (r * d) + (σ * s * f - σ * g) * (σ * s) =
      f - r ^ 2 * (f + t * d) - σ * g * (σ * s) := by
  linear_combination (f * s ^ 2) * hσ + f * hs

/-- Oddness of the fixed primitive normalizes the entire outgoing collar. -/
theorem primitive_at_boundary {G : ℝ → ℝ} (hG : Function.Odd G)
    (σ t : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    G t - σ * G (σ * t) = 0 := by
  rcases hσ with rfl | rfl
  · simp
  · simp [hG t]

def radialRoot (r : ℝ) : ℝ := Real.sqrt (1 - r ^ 2)

theorem radialRoot_hasDerivAt {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt radialRoot (-r / radialRoot r) r := by
  have hp : 0 < 1 - r ^ 2 := by linarith
  have hd := (((hasDerivAt_id r).pow 2).const_sub 1).sqrt hp.ne'
  convert hd using 1
  · rfl
  · dsimp [radialRoot]
    ring

def collarPrimitive (F G : ℝ → ℝ) (σ r t : ℝ) : ℝ :=
  G t - r ^ 2 * t * F t - σ * G (σ * radialRoot r * t)

/-- Actual radial derivative of the explicit primitive, written as the
radial coefficient of the pulled-back canonical one-form. -/
theorem collarPrimitive_hasDerivAt_radial {F G : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (F x) x) (σ r t : ℝ)
    (hσ : σ ^ 2 = 1) (hr : r ^ 2 < 1) :
    HasDerivAt (fun x => collarPrimitive F G σ x t)
      ((-r * t) * F t +
        (σ * radialRoot r * F t - σ * F (σ * radialRoot r * t)) *
          (-σ * r * t / radialRoot r)) r := by
  have hs : radialRoot r ≠ 0 := by
    exact (Real.sqrt_pos.2 (by linarith : 0 < 1 - r ^ 2)).ne'
  have ht : HasDerivAt (fun x => σ * radialRoot x * t)
      (-σ * r * t / radialRoot r) r := by
    convert ((radialRoot_hasDerivAt hr).const_mul σ).mul_const t using 1; ring
  have hp := (((hasDerivAt_id r).pow 2).mul_const t).mul_const (F t)
  have hd := ((hasDerivAt_const r (G t)).sub hp).sub
    (((hG (σ * radialRoot r * t)).comp r ht).const_mul σ)
  convert hd using 1
  · rfl
  · rw [primitive_radial_coefficient σ r t (F t)
      (F (σ * radialRoot r * t)) (radialRoot r) hσ hs]
    simp only [id_eq]
    ring

/-- Actual longitudinal derivative, requiring only the displayed first
derivatives of F and its fixed one-variable primitive G. -/
theorem collarPrimitive_hasDerivAt_longitudinal {F G : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (F x) x) (σ r t d : ℝ)
    (hF : HasDerivAt F d t) (hσ : σ ^ 2 = 1) (hr : r ^ 2 < 1) :
    HasDerivAt (collarPrimitive F G σ r)
      ((-r * t) * (r * d) +
        (σ * radialRoot r * F t - σ * F (σ * radialRoot r * t)) *
          (σ * radialRoot r)) t := by
  have hs : (radialRoot r) ^ 2 + r ^ 2 = 1 := by
    rw [radialRoot, Real.sq_sqrt (by linarith : 0 ≤ 1 - r ^ 2)]
    ring
  have ht : HasDerivAt (fun x => σ * radialRoot r * x)
      (σ * radialRoot r) t := by
    simpa using (hasDerivAt_id t).const_mul (σ * radialRoot r)
  have hp := ((hasDerivAt_id t).const_mul (r ^ 2)).mul hF
  have hd := ((hG t).sub hp).sub
    (((hG (σ * radialRoot r * t)).comp t ht).const_mul σ)
  convert hd using 1
  · rfl
  · rw [primitive_longitudinal_coefficient σ r t (F t)
      (F (σ * radialRoot r * t)) (radialRoot r) d hσ hs]
    simp only [id_eq]
    ring

def graphCoordinate (q : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * Real.sqrt (1 - (q / F t) ^ 2)

/-- Derivative of the actual graph-projection coordinate at fixed q. -/
theorem graphCoordinate_hasDerivAt {F : ℝ → ℝ} (q t d : ℝ)
    (hF : HasDerivAt F d t) (hf : 0 < F t) (hr : (q / F t) ^ 2 < 1) :
    HasDerivAt (graphCoordinate q F)
      (Real.sqrt (1 - (q / F t) ^ 2) +
        t * q ^ 2 * d / (Real.sqrt (1 - (q / F t) ^ 2) * (F t) ^ 3)) t := by
  have hp : 0 < 1 - (q / F t) ^ 2 := by linarith
  have hs : Real.sqrt (1 - (q / F t) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hd := ((((hasDerivAt_const t q).div hF hf.ne').pow 2).const_sub 1).sqrt hp.ne'
  convert (hasDerivAt_id t).mul hd using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- For an even convex rounded absolute value, t*F'(t) is nonnegative.
The graph projection is therefore strictly increasing throughout |q/F|<1. -/
theorem graphCoordinate_deriv_positive {F : ℝ → ℝ} (q t d : ℝ)
    (hF : HasDerivAt F d t) (hf : 0 < F t) (hr : (q / F t) ^ 2 < 1)
    (htd : 0 ≤ t * d) :
    0 < deriv (graphCoordinate q F) t := by
  rw [(graphCoordinate_hasDerivAt q t d hF hf hr).deriv]
  have hs : 0 < Real.sqrt (1 - (q / F t) ^ 2) :=
    Real.sqrt_pos.2 (by linarith)
  have hn : 0 ≤ t * q ^ 2 * d := by nlinarith [mul_nonneg htd (sq_nonneg q)]
  exact add_pos_of_pos_of_nonneg hs (div_nonneg hn (by positivity))

/-- Quantitative control of the transverse graph coordinate. The single
input hg is the Lipschitz bound for F between τ and σ*s*τ, after evenness.
Thus a q-collar stays in a fixed graph band, uniformly along both tails. -/
theorem collar_eta_bound {r s t f g m q : ℝ}
    (hm : 0 < m) (hmf : m ≤ f) (ht : |t| ≤ f)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsr : s ^ 2 + r ^ 2 = 1)
    (hg : |f - g| ≤ (1 - s) * |t|) (hq : q = r * f) :
    |s * f - g| ≤ 2 * q ^ 2 / m := by
  have hf : 0 ≤ f := le_trans hm.le hmf
  have hd : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hsf : |s * f - f| = (1 - s) * f := by
    rw [abs_of_nonpos (by nlinarith [mul_nonneg hd hf])]
    ring
  have he : |s * f - g| ≤ 2 * (1 - s) * f := by
    have h := abs_sub_le (s * f) f g
    rw [hsf] at h
    have hm' := mul_le_mul_of_nonneg_left ht hd
    linarith
  have hsr' : 1 - s ≤ r ^ 2 := by
    nlinarith [mul_nonneg hs hd]
  have hb : |s * f - g| ≤ 2 * r ^ 2 * f :=
    he.trans (by nlinarith [mul_le_mul_of_nonneg_right hsr' hf])
  apply hb.trans
  apply (le_div_iff₀ hm).2
  rw [hq]
  nlinarith [mul_nonneg (sq_nonneg r) (mul_nonneg hf (sub_nonneg.mpr hmf))]


end
end JainFirst.Pairwise.GraphTrace
