module

public import JainFirst.Pairwise.OutgoingStretch
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

theorem scaled_deriv_mul_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ deriv (scaled R) t * t := by
  rw [deriv_scaled hR]
  by_cases ht : 0 ≤ t
  · exact mul_nonneg (slope_nonneg (div_nonneg ht hR.le)) ht
  · have ht' : t < 0 := lt_of_not_ge ht
    have hs := slope_nonneg (show 0 ≤ -(t / R) by exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht'.le hR.le))
    rw [slope_odd] at hs
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ht'.le

theorem outgoingRoot_pos {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.sqrt (1 - r ^ 2) := by
  apply Real.sqrt_pos.mpr
  nlinarith [hr.1, hr.2]

theorem hasDerivAt_outgoingRoot {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
      (-r / Real.sqrt (1 - r ^ 2)) r := by
  have hp : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).sqrt hp.ne'
  convert hd using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
    ring

theorem contDiffAt_outgoingRoot {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun s : ℝ => Real.sqrt (1 - s ^ 2)) r := by
  exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
    (by nlinarith [hr.1, hr.2] : (1 : ℝ) - r ^ 2 ≠ 0)

/-- The first coordinate of the outgoing chart when its second coordinate
is held fixed. This is a genuine function of a scalar, not inverse data. -/
def outgoingBaseSlice (R t r : ℝ) : ℝ :=
  scaled R (t / Real.sqrt (1 - r ^ 2)) * outgoingStretch r

theorem contDiffAt_outgoingBaseSlice (R t : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (outgoingBaseSlice R t) r := by
  exact ((contDiff_scaled R).contDiffAt.comp r
    (contDiffAt_const.div (contDiffAt_outgoingRoot hr) (outgoingRoot_pos hr).ne')).mul
    (contDiffAt_outgoingStretch hr.1)

theorem hasDerivAt_outgoingBaseSlice {R : ℝ} (_hR : 0 < R) (t : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (outgoingBaseSlice R t)
      ((deriv (scaled R) (t / Real.sqrt (1 - r ^ 2)) *
          (t / Real.sqrt (1 - r ^ 2))) *
          (r * outgoingStretch r / (Real.sqrt (1 - r ^ 2)) ^ 2) +
        scaled R (t / Real.sqrt (1 - r ^ 2)) * deriv outgoingStretch r) r := by
  have hn := (outgoingRoot_pos hr).ne'
  have hx := (hasDerivAt_const r t).div (hasDerivAt_outgoingRoot hr) hn
  have hF := ((contDiff_scaled R).differentiable (by simp)
    (t / Real.sqrt (1 - r ^ 2))).hasDerivAt
  have hf := ((contDiffAt_outgoingStretch hr.1).differentiableAt (by simp)).hasDerivAt
  convert (hF.comp r hx).mul hf using 1
  · rfl
  · simp only [Function.comp_apply, Pi.div_apply]
    field_simp [hn]
    ring

theorem outgoingBaseSlice_deriv_pos {R : ℝ} (hR : 0 < R) (t : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 0) :
    0 < deriv (outgoingBaseSlice R t) r := by
  rw [(hasDerivAt_outgoingBaseSlice hR t ⟨hr.1, by linarith [hr.2]⟩).deriv]
  have hrf : 0 ≤ r * outgoingStretch r :=
    mul_nonneg_of_nonpos_of_nonpos hr.2.le (outgoingStretch_neg hr).le
  have hc : 0 ≤ r * outgoingStretch r / (Real.sqrt (1 - r ^ 2)) ^ 2 :=
    div_nonneg hrf (sq_nonneg _)
  have hfirst := mul_nonneg (scaled_deriv_mul_nonneg hR (t / Real.sqrt (1 - r ^ 2))) hc
  have hsecond : 0 < scaled R (t / Real.sqrt (1 - r ^ 2)) * deriv outgoingStretch r :=
    mul_pos (scaled_pos hR _) (by linarith [outgoingStretch_deriv_lower hr.1])
  linarith

theorem strictMonoOn_outgoingBaseSlice {R : ℝ} (hR : 0 < R) (t : ℝ) :
    StrictMonoOn (outgoingBaseSlice R t) (Ioo (-1 : ℝ) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 0)
  · intro r hr
    exact (contDiffAt_outgoingBaseSlice R t ⟨hr.1, by linarith [hr.2]⟩).continuousAt.continuousWithinAt
  · intro r hr
    exact outgoingBaseSlice_deriv_pos hR t (interior_subset hr)

theorem outgoingBaseSlice_neg {R : ℝ} (hR : 0 < R) (t : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 0) :
    outgoingBaseSlice R t r < 0 :=
  mul_neg_of_pos_of_neg (scaled_pos hR _) (outgoingStretch_neg hr)

theorem outgoingBaseSlice_zero (R t : ℝ) : outgoingBaseSlice R t 0 = 0 := by
  simp [outgoingBaseSlice, outgoingStretch_eq_self (by norm_num : -(1 : ℝ) / 4 ≤ 0)]

theorem outgoingBaseSlice_small_value {R : ℝ} (hR : 0 < R) (t : ℝ)
    {q : ℝ} (hq : q < 0) :
    ∃ r ∈ Ioo (-1 : ℝ) 0, outgoingBaseSlice R t r < q := by
  have hd : 0 < R / 2 := by positivity
  obtain ⟨r, hr, hf⟩ := outgoingStretch_small_value (div_neg_of_neg_of_pos hq hd)
  refine ⟨r, hr, ?_⟩
  have hmul := mul_le_mul_of_nonpos_right
    (scaled_lower hR (t / Real.sqrt (1 - r ^ 2))) (outgoingStretch_neg hr).le
  have hlast : R / 2 * outgoingStretch r < q := by
    have hh := (lt_div_iff₀ hd).mp hf
    simpa only [mul_comm] using hh
  exact hmul.trans_lt hlast

theorem outgoingBaseSlice_image {R : ℝ} (hR : 0 < R) (t : ℝ) :
    outgoingBaseSlice R t '' Ioo (-1 : ℝ) 0 = Iio 0 := by
  apply Set.Subset.antisymm
  · rintro q ⟨r, hr, rfl⟩
    exact outgoingBaseSlice_neg hR t hr
  · intro q hq
    change q < 0 at hq
    obtain ⟨r, hr, hval⟩ := outgoingBaseSlice_small_value hR t hq
    have hc : ContinuousOn (outgoingBaseSlice R t) (Icc r 0) := by
      intro s hs
      exact (contDiffAt_outgoingBaseSlice R t
        ⟨lt_of_lt_of_le hr.1 hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
    have hm : q ∈ Icc (outgoingBaseSlice R t r) (outgoingBaseSlice R t 0) := by
      rw [outgoingBaseSlice_zero]
      exact ⟨hval.le, hq.le⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.2.le hc hm
    have hs0 : s < 0 := by
      apply lt_of_le_of_ne hs.2
      intro hh
      rw [hh, outgoingBaseSlice_zero] at he
      linarith
    exact ⟨s, ⟨lt_of_lt_of_le hr.1 hs.1, hs0⟩, he⟩

/-- The explicit outgoing coordinates on one negative semicircle. The sign
of the circle's imaginary part is inserted only when this chart is placed
in the circle. -/
def outgoingBase (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (scaled R p.1 * outgoingStretch p.2, p.1 * Real.sqrt (1 - p.2 ^ 2))

theorem outgoingBase_first_neg {R : ℝ} (hR : 0 < R) (p : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 0) : (outgoingBase R p).1 < 0 :=
  mul_neg_of_pos_of_neg (scaled_pos hR p.1) (outgoingStretch_neg hp)

theorem outgoingBase_recovered_time (R : ℝ) (p : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 0) :
    (outgoingBase R p).2 / Real.sqrt (1 - p.2 ^ 2) = p.1 := by
  exact mul_div_cancel_right₀ p.1
    (outgoingRoot_pos ⟨hp.1, by linarith [hp.2]⟩).ne'

theorem outgoingBase_first_slice (R : ℝ) (p : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 0) :
    (outgoingBase R p).1 = outgoingBaseSlice R (outgoingBase R p).2 p.2 := by
  rw [outgoingBaseSlice, outgoingBase_recovered_time R p hp]
  rfl

/-- No two points on a negative semicircle branch have the same outgoing
coordinates. The proof uses the actual strictly monotone scalar slice. -/
theorem outgoingBase_injOn {R : ℝ} (hR : 0 < R) :
    Set.InjOn (outgoingBase R) {p : ℝ × ℝ | p.2 ∈ Ioo (-1 : ℝ) 0} := by
  intro p hp z hz he
  have hq := congrArg Prod.fst he
  rw [outgoingBase_first_slice R p hp, outgoingBase_first_slice R z hz] at hq
  have ht := congrArg Prod.snd he
  rw [ht] at hq
  have hr : p.2 = z.2 := (strictMonoOn_outgoingBaseSlice hR _).injOn hp hz hq
  apply Prod.ext _ hr
  calc p.1 = (outgoingBase R p).2 / Real.sqrt (1 - p.2 ^ 2) :=
        (outgoingBase_recovered_time R p hp).symm
    _ = (outgoingBase R z).2 / Real.sqrt (1 - z.2 ^ 2) := by rw [ht, hr]
    _ = z.1 := outgoingBase_recovered_time R z hz

/-- Each negative semicircle branch covers the complete outgoing half-plane.
Surjectivity is proved by the intermediate value theorem for the explicit
slice, including its limit towards the removed circle point. -/
theorem outgoingBase_image {R : ℝ} (hR : 0 < R) :
    outgoingBase R '' {p : ℝ × ℝ | p.2 ∈ Ioo (-1 : ℝ) 0} =
      {z : ℝ × ℝ | z.1 < 0} := by
  apply Set.Subset.antisymm
  · rintro z ⟨p, hp, rfl⟩
    exact outgoingBase_first_neg hR p hp
  · intro z hz
    have hz' : z.1 ∈ outgoingBaseSlice R z.2 '' Ioo (-1 : ℝ) 0 := by
      rw [outgoingBaseSlice_image hR]
      exact hz
    obtain ⟨r, hr, he⟩ := hz'
    refine ⟨(z.2 / Real.sqrt (1 - r ^ 2), r), hr, ?_⟩
    apply Prod.ext
    · exact he
    · exact div_mul_cancel₀ z.2 (outgoingRoot_pos ⟨hr.1, by linarith [hr.2]⟩).ne'

theorem contDiffAt_outgoingBase (R : ℝ) (p : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (outgoingBase R) p := by
  exact (((contDiff_scaled R).contDiffAt.comp p contDiffAt_fst).mul
    ((contDiffAt_outgoingStretch hp.1).comp p contDiffAt_snd)).prodMk
    (contDiffAt_fst.mul ((contDiffAt_outgoingRoot hp).comp p contDiffAt_snd))

theorem outgoingBase_fderiv_apply (R : ℝ) (p u : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    fderiv ℝ (outgoingBase R) p u =
      (deriv (scaled R) p.1 * outgoingStretch p.2 * u.1 +
          scaled R p.1 * deriv outgoingStretch p.2 * u.2,
       Real.sqrt (1 - p.2 ^ 2) * u.1 -
          p.1 * p.2 / Real.sqrt (1 - p.2 ^ 2) * u.2) := by
  have hF := ((contDiff_scaled R).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp
    p (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) _ p)
  have hf := ((contDiffAt_outgoingStretch hp.1).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
    p (hasFDerivAt_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) _ p)
  have hs := (hasDerivAt_outgoingRoot hp).hasFDerivAt.comp
    p (hasFDerivAt_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) _ p)
  have hd := (hF.mul hf).prodMk ((hasFDerivAt_fst :
    HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) _ p).mul hs)
  change HasFDerivAt (outgoingBase R) _ p at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply]
  apply Prod.ext <;> dsimp <;> ring

private theorem pair_linear_injective {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => (a * p.1 + b * p.2, c * p.1 + d * p.2)) := by
  intro p z he
  have hx : a * p.1 + b * p.2 - (a * z.1 + b * z.2) = 0 :=
    sub_eq_zero.mpr (congrArg Prod.fst he)
  have hy : c * p.1 + d * p.2 - (c * z.1 + d * z.2) = 0 :=
    sub_eq_zero.mpr (congrArg Prod.snd he)
  have hp : (a * d - b * c) * (p.1 - z.1) = 0 := by
    linear_combination d * hx - b * hy
  have hq : (a * d - b * c) * (p.2 - z.2) = 0 := by
    linear_combination a * hy - c * hx
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left h))

/-- The chart is everywhere nonsingular on either outgoing branch. In
particular no separate immersion hypothesis is needed for the new source. -/
theorem outgoingBase_fderiv_injective {R : ℝ} (hR : 0 < R) (p : ℝ × ℝ)
    (hp : p.2 ∈ Ioo (-1 : ℝ) 0) :
    Function.Injective (fderiv ℝ (outgoingBase R) p) := by
  have hs := outgoingRoot_pos ⟨hp.1, by linarith [hp.2]⟩
  have hfirst : 0 ≤ (deriv (scaled R) p.1 * p.1) *
      (p.2 * outgoingStretch p.2) / Real.sqrt (1 - p.2 ^ 2) := by
    exact div_nonneg (mul_nonneg (scaled_deriv_mul_nonneg hR p.1)
      (mul_nonneg_of_nonpos_of_nonpos hp.2.le (outgoingStretch_neg hp).le)) hs.le
  have hsecond : 0 < scaled R p.1 * deriv outgoingStretch p.2 *
      Real.sqrt (1 - p.2 ^ 2) := by
    exact mul_pos (mul_pos (scaled_pos hR p.1)
      (by linarith [outgoingStretch_deriv_lower hp.1])) hs
  have hdet : deriv (scaled R) p.1 * outgoingStretch p.2 *
      (-(p.1 * p.2 / Real.sqrt (1 - p.2 ^ 2))) -
      (scaled R p.1 * deriv outgoingStretch p.2) * Real.sqrt (1 - p.2 ^ 2) ≠ 0 := by
    have hid : deriv (scaled R) p.1 * outgoingStretch p.2 *
        (-(p.1 * p.2 / Real.sqrt (1 - p.2 ^ 2))) -
        (scaled R p.1 * deriv outgoingStretch p.2) * Real.sqrt (1 - p.2 ^ 2) =
        -((deriv (scaled R) p.1 * p.1) *
          (p.2 * outgoingStretch p.2) / Real.sqrt (1 - p.2 ^ 2) +
            scaled R p.1 * deriv outgoingStretch p.2 * Real.sqrt (1 - p.2 ^ 2)) := by ring
    rw [hid]
    linarith
  intro u v huv
  apply pair_linear_injective hdet
  simpa only [outgoingBase_fderiv_apply R p u ⟨hp.1, by linarith [hp.2]⟩,
    outgoingBase_fderiv_apply R p v ⟨hp.1, by linarith [hp.2]⟩,
    neg_mul, sub_eq_add_neg] using huv

end JainFirst.Pairwise.GraphTrace
