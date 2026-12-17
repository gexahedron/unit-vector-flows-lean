module

public import TauCeti.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Angular coordinates for expanding finitely many boundary punctures

For radius `r < 1`, subtracting the average argument of the vectors from the
boundary punctures has angular derivative at least one half. On the boundary,
each puncture opens into an interval. This file starts the explicit construction
of the initial polygon expansions; it does not assume an expanded source.
-/

public noncomputable section

open Complex Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

set_option backward.isDefEq.respectTransparency false

/-- A point on the circle of radius `r`. -/
def point (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- Argument of the vector from a point on a concentric circle to `1`. -/
def punctureArg (r t : ℝ) : ℝ := (1 - point r t).arg

/-- The derivative of the single-puncture angular contribution. -/
def punctureSlope (r t : ℝ) : ℝ :=
  ((-Complex.I * point r t) / (1 - point r t)).im

theorem norm_point {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖point r t‖ = r := by
  simp [point, abs_of_nonneg hr]

theorem one_sub_point_mem_slitPlane {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    1 - point r t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hre := Complex.re_le_norm (point r t)
  rw [norm_point hr] at hre
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- A single puncture contributes angular derivative at most one half. -/
theorem punctureSlope_le_half {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    punctureSlope r t ≤ 1 / 2 := by
  let z := point r t
  have hz : ‖z‖ < 1 := by simpa [z, norm_point hr] using hr₁
  have hn : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hd : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hn
  have hsq : z.re ^ 2 + z.im ^ 2 < 1 := by
    calc
      _ = Complex.normSq z := by simp [Complex.normSq_apply, pow_two]
      _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      _ < 1 := by nlinarith [norm_nonneg z]
  change ((-Complex.I * z) / (1 - z)).im ≤ 1 / 2
  rw [Complex.div_im, ← sub_div]
  apply (div_le_iff₀ hd).2
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_mul, zero_sub, neg_mul, one_mul,
    zero_add, Complex.normSq_apply]
  nlinarith

/-- The ordinary real derivative of the explicit argument contribution. -/
theorem hasDerivAt_punctureArg {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    HasDerivAt (punctureArg r) (punctureSlope r t) t := by
  have hf := ((((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp).const_mul (r : ℂ)).const_sub 1
  have hs := one_sub_point_mem_slitPlane hr hr₁ t
  have ha := hf.hasFDerivAt_arg hs
  have h := ha.comp_hasDerivAt t (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  convert h using 1
  · rfl
  · simp only [punctureSlope, point, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Complex.ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul, one_mul,
      Complex.ofReal_one, id_eq]
    congr 1
    ring

/-- Angular map before the constant rotation fixing the final interval positions. -/
def angleMap {n : ℕ} (a : Fin (n + 1) → ℝ) (r t : ℝ) : ℝ :=
  t - (∑ i, punctureArg r (t - a i)) / (n + 1 : ℝ)

/-- The explicit angular map has a positive derivative on every interior circle. -/
theorem hasDerivAt_angleMap {n : ℕ} (a : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    HasDerivAt (angleMap a r)
      (1 - (∑ i, punctureSlope r (t - a i)) / (n + 1 : ℝ)) t := by
  have hi (i : Fin (n + 1)) :
      HasDerivAt (fun x : ℝ ↦ punctureArg r (x - a i)) (punctureSlope r (t - a i)) t := by
    convert! (hasDerivAt_punctureArg hr hr₁ (t - a i)).comp t
      ((hasDerivAt_id t).sub_const (a i)) using 1
    simp only [mul_one]
  have hs : HasDerivAt (fun x : ℝ ↦ ∑ i, punctureArg r (x - a i))
      (∑ i, punctureSlope r (t - a i)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)
  unfold angleMap
  convert! (hasDerivAt_id t).sub (hs.div_const (n + 1 : ℝ)) using 1

theorem half_le_deriv_angleMap {n : ℕ} (a : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    1 / 2 ≤ deriv (angleMap a r) t := by
  rw [(hasDerivAt_angleMap a hr hr₁ t).deriv]
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hs : (∑ i : Fin (n + 1), punctureSlope r (t - a i)) ≤ (n + 1 : ℝ) / 2 := by
    calc
      _ ≤ ∑ _i : Fin (n + 1), (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ punctureSlope_le_half hr hr₁ (t - a i)
      _ = _ := by simp; ring
  have hh : (∑ i : Fin (n + 1), punctureSlope r (t - a i)) / (n + 1 : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).2
    nlinarith
  linarith

/-- Radial circles keep their cyclic order under the expansion map. -/
theorem strictMono_angleMap {n : ℕ} (a : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) : StrictMono (angleMap a r) :=
  strictMono_of_deriv_pos fun t ↦ lt_of_lt_of_le (by norm_num) (half_le_deriv_angleMap a hr hr₁ t)

end JainFirst.DiscBoundaryExpansion
