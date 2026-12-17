module

public import JainFirst.Pairwise.RoundedAbsoluteValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- A nonnegative numerator which vanishes before the outgoing semicircle
has moved away from its attaching face. -/
def outgoingStretchNumerator (r : ℝ) : ℝ :=
  (scaled 1 (-4 * r - 2) + (-4 * r - 2)) / 2

theorem contDiff_outgoingStretchNumerator :
    ContDiff ℝ ∞ outgoingStretchNumerator := by
  unfold outgoingStretchNumerator
  have hF := contDiff_scaled 1
  fun_prop

theorem outgoingStretchNumerator_nonneg (r : ℝ) :
    0 ≤ outgoingStretchNumerator r := by
  have h := abs_le_scaled (by norm_num : (0 : ℝ) < 1) (-4 * r - 2)
  have h' := neg_abs_le (-4 * r - 2)
  unfold outgoingStretchNumerator
  linarith

theorem outgoingStretchNumerator_zero {r : ℝ} (hr : -(1 : ℝ) / 4 ≤ r) :
    outgoingStretchNumerator r = 0 := by
  have hx : -4 * r - 2 ≤ -1 := by linarith
  have hab : 1 ≤ |-4 * r - 2| := by
    rw [abs_of_neg (by linarith : -4 * r - 2 < 0)]
    linarith
  rw [outgoingStretchNumerator,
    scaled_eq_abs_of_radius_le (by norm_num : (0 : ℝ) < 1) hab,
    abs_of_neg (by linarith : -4 * r - 2 < 0)]
  ring

theorem outgoingStretchNumerator_tail {r : ℝ} (hr : r ≤ -(3 : ℝ) / 4) :
    outgoingStretchNumerator r = -4 * r - 2 := by
  have hx : 1 ≤ -4 * r - 2 := by linarith
  have hab : 1 ≤ |-4 * r - 2| := by
    rwa [abs_of_pos (by linarith : 0 < -4 * r - 2)]
  rw [outgoingStretchNumerator,
    scaled_eq_abs_of_radius_le (by norm_num : (0 : ℝ) < 1) hab,
    abs_of_pos (by linarith : 0 < -4 * r - 2)]
  ring

theorem hasDerivAt_outgoingStretchNumerator (r : ℝ) :
    HasDerivAt outgoingStretchNumerator
      (-2 * (RoundedAbsoluteValue.slope (-4 * r - 2) + 1)) r := by
  have hx : HasDerivAt (fun s : ℝ => -4 * s - 2) (-4) r := by
    simpa using ((hasDerivAt_id r).const_mul (-4)).sub_const 2
  have hF := (hasDerivAt_scaled (by norm_num : (0 : ℝ) < 1) (-4 * r - 2)).comp r hx
  convert (hF.add hx).div_const 2 using 1
  · rfl
  · simp only [div_one]
    ring

theorem outgoingStretchNumerator_deriv_nonpos (r : ℝ) :
    deriv outgoingStretchNumerator r ≤ 0 := by
  rw [(hasDerivAt_outgoingStretchNumerator r).deriv]
  have h := (abs_le.mp (slope_abs_le_one (-4 * r - 2))).1
  linarith

/-- A smooth stretching of the negative semicircle. It is the identity near
the attaching face and tends to minus infinity at the removed circle point. -/
def outgoingStretch (r : ℝ) : ℝ :=
  r - outgoingStretchNumerator r / (1 + r)

theorem contDiffAt_outgoingStretch {r : ℝ} (hr : -1 < r) :
    ContDiffAt ℝ ∞ outgoingStretch r := by
  exact contDiffAt_id.sub (contDiff_outgoingStretchNumerator.contDiffAt.div
    (contDiffAt_const.add contDiffAt_id) (by linarith))

theorem outgoingStretch_eq_self {r : ℝ} (hr : -(1 : ℝ) / 4 ≤ r) :
    outgoingStretch r = r := by
  simp [outgoingStretch, outgoingStretchNumerator_zero hr]

theorem outgoingStretch_le_self {r : ℝ} (hr : -1 < r) :
    outgoingStretch r ≤ r := by
  have h := div_nonneg (outgoingStretchNumerator_nonneg r) (by linarith : 0 ≤ 1 + r)
  unfold outgoingStretch
  linarith

theorem outgoingStretch_neg {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 0) :
    outgoingStretch r < 0 :=
  (outgoingStretch_le_self hr.1).trans_lt hr.2

theorem hasDerivAt_outgoingStretch {r : ℝ} (hr : -1 < r) :
    HasDerivAt outgoingStretch
      (1 - (deriv outgoingStretchNumerator r * (1 + r) -
        outgoingStretchNumerator r) / (1 + r) ^ 2) r := by
  have hn := (contDiff_outgoingStretchNumerator.differentiable (by simp) r).hasDerivAt
  convert (hasDerivAt_id r).sub
    (hn.div ((hasDerivAt_id r).const_add 1) (by linarith : (1 : ℝ) + r ≠ 0)) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem outgoingStretch_deriv_lower {r : ℝ} (hr : -1 < r) :
    1 ≤ deriv outgoingStretch r := by
  rw [(hasDerivAt_outgoingStretch hr).deriv]
  have hnum : deriv outgoingStretchNumerator r * (1 + r) -
      outgoingStretchNumerator r ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (outgoingStretchNumerator_deriv_nonpos r) (by linarith : 0 ≤ 1 + r)
    linarith [outgoingStretchNumerator_nonneg r]
  have hdiv := div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (1 + r))
  linarith

theorem strictMonoOn_outgoingStretch : StrictMonoOn outgoingStretch (Ioi (-1 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (-1 : ℝ))
  · exact fun r hr => (contDiffAt_outgoingStretch hr).continuousAt.continuousWithinAt
  · intro r hr
    have hh : -1 < r := interior_subset hr
    linarith [outgoingStretch_deriv_lower hh]

theorem outgoingStretch_tail {r : ℝ} (hr : -1 < r) (ht : r ≤ -(3 : ℝ) / 4) :
    outgoingStretch r = r + 4 - 2 / (1 + r) := by
  rw [outgoingStretch, outgoingStretchNumerator_tail ht]
  field_simp [show (1 : ℝ) + r ≠ 0 by linarith]
  ring

/-- An explicit point strictly to the left of any prescribed negative value. -/
theorem outgoingStretch_small_value {q : ℝ} (hq : q < 0) :
    ∃ r ∈ Ioo (-1 : ℝ) 0, outgoingStretch r < q := by
  let r : ℝ := -1 + 1 / (8 - q)
  have hd : 0 < 8 - q := by linarith
  have hi : 0 < 1 / (8 - q) := one_div_pos.mpr hd
  have hu : 1 / (8 - q) < 1 / 8 := by
    apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 8)
    linarith
  have hr : -1 < r := by dsimp [r]; linarith
  have ht : r ≤ -(3 : ℝ) / 4 := by dsimp [r]; linarith
  refine ⟨r, ⟨hr, by linarith⟩, ?_⟩
  rw [outgoingStretch_tail hr ht]
  have he : 2 / (1 + r) = 2 * (8 - q) := by
    dsimp [r]
    field_simp
    ring
  rw [he]
  linarith

/-- The stretched negative semicircle has precisely the complete negative
half-line as its image, with no endpoint added to the source. -/
theorem outgoingStretch_image : outgoingStretch '' Ioo (-1 : ℝ) 0 = Iio 0 := by
  apply Set.Subset.antisymm
  · rintro q ⟨r, hr, rfl⟩
    exact outgoingStretch_neg hr
  · intro q hq
    change q < 0 at hq
    obtain ⟨r, hr, hval⟩ := outgoingStretch_small_value hq
    have hc : ContinuousOn outgoingStretch (Icc r 0) := by
      intro s hs
      exact (contDiffAt_outgoingStretch (lt_of_lt_of_le hr.1 hs.1)).continuousAt.continuousWithinAt
    have hzero : outgoingStretch 0 = 0 := outgoingStretch_eq_self (by norm_num)
    have hm : q ∈ Icc (outgoingStretch r) (outgoingStretch 0) := by
      rw [hzero]
      exact ⟨hval.le, hq.le⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.2.le hc hm
    have hs0 : s < 0 := by
      apply lt_of_le_of_ne hs.2
      intro hh
      rw [hh, hzero] at he
      linarith
    exact ⟨s, ⟨lt_of_lt_of_le hr.1 hs.1, hs0⟩, he⟩

end JainFirst.Pairwise.GraphTrace
