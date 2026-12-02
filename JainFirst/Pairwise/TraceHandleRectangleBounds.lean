module

public import JainFirst.Pairwise.TraceHandleRectangle

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

/-- Well inside the positive semicircle, the completions change only the
planar coordinate. The reduced coordinate is the original handle coordinate. -/
theorem completedLocalTrace_second_on_inner_semicircle {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : completedTraceDomain) (hp : (1 : ℝ) / 2 < (p.val.2 : ℂ).re) :
    (completedLocalTrace R ν p).2 = (rotatedRoundedHandle R ν p).2 := by
  have hr : 0 ≤ (p.val.2 : ℂ).re := by linarith
  have hb : R / 8 < |(roundedHandleBase R p).1| := by
    have hf := scaled_lower hR p.val.1
    have hmul := mul_le_mul_of_nonneg_left hf hr
    have hpos : R / 8 < (roundedHandleBase R p).1 := by
      change R / 8 < (p.val.2 : ℂ).re * scaled R p.val.1
      nlinarith
    exact hpos.trans_le (le_abs_self _)
  change (completedHandle R ν p).2 = _
  rw [completedHandle_incoming R ν p hr]
  unfold horizontalIncomingHandle
  split_ifs with hq
  · rw [horizontalIncomingProduct_formula hR]
    have ht := roundedHandle_time_large_of_positive_base hR p (by linarith)
    have hf := scaled_eq_abs_of_radius_le hR ht.le
    rw [← roundedHandleEndSign_mul p] at hf
    simp only [rotatedRoundedHandle, roundedHandle, hf, roundedHandleBase]
    push_cast
    ring
  · rw [globalFlattenedHandle_eq_original hR 1 ν p hb]

/-- Unit diagonal rotation gives a uniform annulus-coordinate bound. -/
theorem trace_annulus_coordinate_bound {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1) (t : I) :
    |collarCoordinate t / (2 * ν.im)| ≤ (1 : ℝ) / 4 := by
  have hs : 2 * ν.im ^ 2 = 1 := by
    rw [Complex.normSq_apply, hν] at hunit
    nlinarith
  have hb : (1 : ℝ) / 2 ≤ |ν.im| := by
    nlinarith [sq_abs ν.im, abs_nonneg ν.im]
  have hn : 0 < 2 * |ν.im| := by linarith
  have hd : |collarCoordinate t| ≤ (1 : ℝ) / 4 := by
    have hb := collarCoordinate_bound t
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hn]
  nlinarith

/-- Every point of the compact source rectangle stays strictly in the
positive semicircle, for a section taken beyond q=1. -/
theorem traceHandleRectangle_re_gt_half {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × I) :
    (1 : ℝ) / 2 < ((traceHandleRectangle hR ν q hq p).val.2 : ℂ).re := by
  let d := collarCoordinate p.2 / (2 * ν.im)
  let ρ := incomingRadius (q,-d)
  have hd : |d| ≤ (1 : ℝ) / 4 := trace_annulus_coordinate_bound hν hunit p.2
  have hr : 0 < ρ := incomingRadius_pos (q,-d) (by linarith)
  have hs : ρ ^ 2 = q ^ 2 + d ^ 2 := by
    simp only [ρ, incomingRadius_sq, neg_sq]
  have hu : ρ < 2 * q := by
    nlinarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
  change (1 : ℝ) / 2 < q / incomingRadius (q, -1 * collarCoordinate p.2 / (2 * ν.im))
  simp only [neg_one_mul, neg_div]
  change (1 : ℝ) / 2 < q / ρ
  exact (lt_div_iff₀ hr).mpr (by linarith)

/-- The complete rectangle lies in one injective longitude chart and far
from both polar levels. The estimate applies to the actual completed map. -/
theorem traceHandleRectangle_second_norm_le {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × I) :
    ‖(completedLocalTrace R ν (traceHandleRectangle hR ν q hq p)).2‖ ≤ (3 : ℝ) / 4 := by
  let d := collarCoordinate p.2 / (2 * ν.im)
  let ρ := incomingRadius (q,-d)
  let τ := (2 * (p.1 : ℝ) - 1) * ρ
  have hρ : 0 < ρ := incomingRadius_pos (q,-d) (by linarith)
  have hρq : q ≤ ρ := incomingRadius_fst_le (q,-d)
  have hd : |d| ≤ (1 : ℝ) / 4 := trace_annulus_coordinate_bound hν hunit p.2
  have hτ : |τ| ≤ ρ := by
    have hu : |2 * (p.1 : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩
    dsimp only [τ]
    rw [abs_mul, abs_of_pos hρ]
    nlinarith
  have hF : scaled R τ + |τ| ≤ 3 * ρ := by
    have hu := roundedRadius_upper_bound hR τ
    linarith
  have hn : ‖ν‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hunit
    nlinarith [norm_nonneg ν]
  have hraw : ‖((scaled R τ : ℂ) - Complex.I * (τ : ℂ))‖ ≤ scaled R τ + |τ| := by
    convert norm_sub_le (scaled R τ : ℂ) (Complex.I * (τ : ℂ)) using 1
    simp [abs_of_pos (scaled_pos hR τ)]
  have hs : |(-d) / ρ| ≤ (1 / 4 : ℝ) / ρ := by
    rw [abs_div, abs_neg, abs_of_pos hρ]
    exact (div_le_div_iff_of_pos_right hρ).mpr hd
  rw [completedLocalTrace_second_on_inner_semicircle hR ν _
    (traceHandleRectangle_re_gt_half hR hν hunit q hq hq1 p)]
  have he : (rotatedRoundedHandle R ν (traceHandleRectangle hR ν q hq p)).2 =
      ν * (((scaled R τ : ℂ) - Complex.I * (τ : ℂ)) * ((-d / ρ : ℝ) : ℂ)) := by
    simp only [traceHandleRectangle, incomingFacePoint, incomingTraceCoordinates,
      incomingCirclePoint, rotatedRoundedHandle, roundedHandle, one_mul, neg_one_mul, neg_div]
    rfl
  rw [he, norm_mul, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖((scaled R τ : ℂ) - Complex.I * (τ : ℂ))‖ * |(-d) / ρ|
        ≤ (scaled R τ + |τ|) * |(-d) / ρ| :=
      mul_le_mul_of_nonneg_right hraw (abs_nonneg _)
    _ ≤ (3 * ρ) * ((1 / 4 : ℝ) / ρ) :=
      mul_le_mul hF hs (abs_nonneg _) (by positivity)
    _ = 3 / 4 := by field_simp [hρ.ne']

end JainFirst.Pairwise.GraphTrace
