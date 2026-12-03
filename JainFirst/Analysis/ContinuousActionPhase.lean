module

public import JainFirst.Analysis.StripShiftIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar phases for continuous real actions

A compactly supported average of a continuous scalar observation has a
continuous derivative in the action parameter. If time one moves the
chosen point, a bump separates two averages. The mean-value theorem and
a shift of the averaging window then give a simple phase through that
point. No differentiability of the action or its parameter space is used.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)

/-- A continuous real action admits a jointly continuous simple scalar
phase near every point moved by time one. The phase derivative is
continuous on the full product with the original metric parameter space.
Its covariance holds for every point, not just along the chosen orbit. -/
theorem exists_continuous_action_phase {Y : Type} [MetricSpace Y]
    (shift : ℝ → Y → Y) (hshift : Continuous (uncurry shift))
    (hzero : ∀ y, shift 0 y = y)
    (hadd : ∀ a b y, shift (a + b) y = shift a (shift b y))
    (y₀ : Y) (hmoved : shift 1 y₀ ≠ y₀) :
    ∃ F : ℝ → Y → ℝ,
      Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × Y ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      (∀ a y, DifferentiableAt ℝ (fun r ↦ F r y) a) ∧
      F 0 y₀ = 0 ∧ 0 < deriv (fun r ↦ F r y₀) 0 ∧
      ∀ a y, F a y = F 0 (shift a y) := by
  let e : Point := (1, 0)
  let v (y : Y) (z : Point) : ℝ := dist (shift z.1 y) y₀
  have hv : Continuous (uncurry v) :=
    (hshift.comp (continuous_snd.fst.prodMk continuous_fst)).dist continuous_const
  have hvy (y : Y) : Continuous (v y) :=
    hv.comp (continuous_const.prodMk continuous_id)
  let d (z : Point) : ℝ := v y₀ (z + e) - v y₀ z
  have hd : Continuous d :=
    ((hvy y₀).comp (continuous_id.add continuous_const)).sub (hvy y₀)
  have hd₀ : 0 < d 0 := by
    simpa [d, v, e, hzero] using dist_pos.mpr hmoved
  obtain ⟨β, hβsupport, hβcompact, hβsmooth, hβrange, hβ₀⟩ :=
    exists_contDiff_tsupport_subset (n := (1 : ℕ∞))
      ((isOpen_lt continuous_const hd).mem_nhds hd₀)
  have hβnonneg (z : Point) : 0 ≤ β z := (hβrange (mem_range_self z)).1
  let K (p : Point × ℝ) : ℝ := β p.1 * p.2
  have hK : ContDiff ℝ 1 K := (hβsmooth.comp contDiff_fst).mul contDiff_snd
  have hKs (z : Point) (a : ℝ) (hz : z ∉ tsupport β) : K (z, a) = 0 := by
    have hb : β z = 0 := by
      by_contra hb
      exact hz (subset_closure hb)
    simp only [K, hb, zero_mul]
  let P (a : ℝ) (y : Y) := stripShiftIntegral K e (v y) a
  obtain ⟨hP, hP₁, hPderiv⟩ :=
    stripShiftIntegral_hasDerivAt_continuous K hK hβcompact hKs e v hv
  have hPd : Continuous (fun p : ℝ × Y ↦ deriv (fun a ↦ P a p.2) p.1) :=
    hP₁.congr fun p ↦ (hPderiv p.1 p.2).deriv.symm
  have hI (a : ℝ) : Integrable (fun z : Point ↦ β z * v y₀ (z + a • e)) := by
    have hc : Continuous (fun z : Point ↦ β z * v y₀ (z + a • e)) :=
      hβsmooth.continuous.mul ((hvy y₀).comp (continuous_id.add continuous_const))
    exact hc.integrable_of_hasCompactSupport hβcompact.mul_right
  have hpositive : 0 < ∫ z : Point, β z * d z := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Point))
      (hβsmooth.continuous.mul hd)
      ((hβsmooth.continuous.mul hd).integrable_of_hasCompactSupport hβcompact.mul_right)
    · intro z
      change 0 ≤ β z * d z
      by_cases hb : β z = 0
      · simp only [hb, zero_mul, le_refl]
      · exact mul_nonneg (hβnonneg z) (hβsupport (subset_closure hb)).le
    · change β 0 * d 0 ≠ 0
      rw [hβ₀, one_mul]
      exact ne_of_gt hd₀
  have hdiff : P 1 y₀ - P 0 y₀ = ∫ z : Point, β z * d z := by
    change (∫ z : Point, β z * v y₀ (z + (1 : ℝ) • e)) -
      (∫ z : Point, β z * v y₀ (z + (0 : ℝ) • e)) = _
    rw [← integral_sub (hI 1) (hI 0)]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by simp only [d, one_smul, zero_smul, add_zero, mul_sub]
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (fun a ↦ P a y₀)
    (show (0 : ℝ) < 1 by norm_num)
    ((hP.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun a _ ↦ (hPderiv a y₀).differentiableAt.differentiableWithinAt)
  have hcpos : 0 < deriv (fun a ↦ P a y₀) c := by
    rw [hc, sub_zero, div_one, hdiff]
    exact hpositive
  have hPshift (a r : ℝ) (y : Y) : P r (shift a y) = P (r + a) y := by
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    have hcoord (b : ℝ) : (z + b • e).1 = z.1 + b := by simp [e]
    change K (z, dist (shift (z + r • e).1 (shift a y)) y₀) =
      K (z, dist (shift (z + (r + a) • e).1 y) y₀)
    rw [hcoord, hcoord, ← hadd, add_assoc]
  let F (a : ℝ) (y : Y) := P (a + c) y - P c y₀
  have hFd (a : ℝ) (y : Y) :
      HasDerivAt (fun r ↦ F r y) (deriv (fun r ↦ P r y) (a + c)) a := by
    have H := (hPderiv (a + c) y).differentiableAt.hasDerivAt
    simpa only [F, P, Function.comp_apply, id_eq, mul_one] using
      (H.comp a ((hasDerivAt_id a).add_const c)).sub_const (P c y₀)
  refine ⟨F, ?_, ?_, fun a y ↦ (hFd a y).differentiableAt, ?_, ?_, ?_⟩
  · exact (hP.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
      continuous_const
  · exact (hPd.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).congr
      fun p ↦ (hFd p.1 p.2).deriv.symm
  · simp only [F, zero_add, sub_self]
  · rw [(hFd 0 y₀).deriv, zero_add]
    exact hcpos
  · intro a y
    simp only [F, zero_add, hPshift, add_comm c a]

end JainFirst.Analysis
