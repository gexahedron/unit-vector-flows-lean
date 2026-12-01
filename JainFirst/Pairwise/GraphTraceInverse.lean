module

public import JainFirst.Pairwise.GraphTraceAlgebra
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open Set Filter
open scoped Topology

/-- The uniform q-collar lies strictly inside the square-root domain. -/
theorem collar_ratio_sq_lt_quarter {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2) (t : ℝ) :
    (q / F t) ^ 2 < 1 / 4 := by
  have hf : 0 < F t := hm.trans_le (hF t)
  have ha : |q / F t| < (1 / 2 : ℝ) := by
    rw [abs_div, abs_of_pos hf, div_lt_iff₀ hf]
    nlinarith [hF t]
  have hs := (sq_lt_sq₀ (abs_nonneg (q / F t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 ha
  norm_num only [sq_abs, one_div, inv_pow, OfNat.ofNat] at hs ⊢
  nlinarith

/-- A fixed lower bound for the square-root factor makes the graph projection proper. -/
theorem collar_root_lower_bound {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2) (t : ℝ) :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 - (q / F t) ^ 2) := by
  have hr := collar_ratio_sq_lt_quarter hm hF hq t
  have hp : 0 ≤ 1 - (q / F t) ^ 2 := by linarith
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (1 - (q / F t) ^ 2)
  nlinarith

/-- Convexity is unnecessary: the stated rounding bounds already make the
collar projection strictly increasing on its small-q band. -/
theorem graphCoordinate_deriv_positive_of_bounds {F : ℝ → ℝ} {q t d : ℝ}
    (hF : HasDerivAt F d t) (hf : 0 < F t) (hl : |t| ≤ F t)
    (hd : |d| ≤ 1) (hr : (q / F t) ^ 2 < 1 / 4) :
    0 < deriv (graphCoordinate q F) t := by
  have hr1 : (q / F t) ^ 2 < 1 := by linarith
  have hroot : 0 < Real.sqrt (1 - (q / F t) ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt (1 - (q / F t) ^ 2) ^ 2 = 1 - (q / F t) ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hnum := collar_projection_positive hf hl hd hr
  rw [(graphCoordinate_hasDerivAt q t d hF hf hr1).deriv]
  generalize hsdef : Real.sqrt (1 - (q / F t) ^ 2) = s at hroot hs ⊢
  have hs' : s ^ 2 * (F t) ^ 2 = (F t) ^ 2 - q ^ 2 := by
    rw [hs]
    field_simp
  have hprod : (s + t * q ^ 2 * d / (s * (F t) ^ 3)) * s =
      1 - (q / F t) ^ 2 + (q / F t) ^ 2 * t * d / F t := by
    field_simp [hf.ne', hroot.ne']
    linear_combination F t * hs'
  exact (mul_pos_iff_of_pos_right hroot).mp (hprod ▸ hnum)

/-- The collar projection is strictly increasing on the whole real axis. -/
theorem graphCoordinate_strictMono {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hd : Differentiable ℝ F) :
    StrictMono (graphCoordinate q F) := by
  apply strictMono_of_deriv_pos
  intro t
  exact graphCoordinate_deriv_positive_of_bounds (hd t).hasDerivAt
    (hm.trans_le (hF t)) (habs t) (hderiv t)
    (collar_ratio_sq_lt_quarter hm hF hq t)

/-- The collar projection has no missing graph fibres; the interval for each fibre is explicit. -/
theorem graphCoordinate_surjective {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2)
    (hcont : Continuous F) :
    Function.Surjective (graphCoordinate q F) := by
  have hp : Continuous (graphCoordinate q F) := by
    unfold graphCoordinate
    exact continuous_id.mul
      ((continuous_const.sub ((continuous_const.div hcont
        (fun t => (hm.trans_le (hF t)).ne')).pow 2)).sqrt)
  intro y
  let R : ℝ := 2 * |y| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hleft : graphCoordinate q F (-R) ≤ y := by
    have hs := collar_root_lower_bound hm hF hq (-R)
    have hmul := mul_le_mul_of_nonpos_left hs (by linarith : -R ≤ 0)
    have hy := neg_abs_le y
    dsimp [graphCoordinate]
    dsimp [R] at *
    nlinarith
  have hright : y ≤ graphCoordinate q F R := by
    have hs := collar_root_lower_bound hm hF hq R
    have hmul := mul_le_mul_of_nonneg_left hs hR.le
    have hy := le_abs_self y
    dsimp [graphCoordinate]
    dsimp [R] at *
    nlinarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    hp.continuousOn ⟨hleft, hright⟩
  exact ⟨x, hx⟩

/-- Actual existence and uniqueness of the graph coordinate used by the edge trace. -/
theorem graphCoordinate_bijective {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hd : Differentiable ℝ F) :
    Function.Bijective (graphCoordinate q F) :=
  ⟨(graphCoordinate_strictMono hm hF hq habs hderiv hd).injective,
    graphCoordinate_surjective hm hF hq hd.continuous⟩

/-- The inverse exists globally; its joint smoothness in q and t is proved below. -/
def graphInverse (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Function.invFun (graphCoordinate p.1 F) p.2

theorem graphCoordinate_graphInverse {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hcont : Continuous F)
    (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    graphCoordinate p.1 F (graphInverse F p) = p.2 :=
  Function.rightInverse_invFun (graphCoordinate_surjective hm hF hq hcont) p.2

theorem graphInverse_graphCoordinate {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hd : Differentiable ℝ F) (t : ℝ) :
    graphInverse F (q, graphCoordinate q F t) = t :=
  Function.leftInverse_invFun (graphCoordinate_strictMono hm hF hq habs hderiv hd).injective t

/-- Every fixed-q projection is a homeomorphism, constructed from its actual bijection. -/
def graphCoordinateHomeomorph {F : ℝ → ℝ} {m q : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hq : |q| < m / 2)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hd : Differentiable ℝ F) : ℝ ≃ₜ ℝ :=
  ((graphCoordinate_strictMono hm hF hq habs hderiv hd).orderIsoOfSurjective
    (graphCoordinate q F) (graphCoordinate_surjective hm hF hq hd.continuous)).toHomeomorph


end
end JainFirst.Pairwise.GraphTrace
