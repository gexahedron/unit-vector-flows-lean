module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An elementary energy bound for a strip leaving a boundary neighbourhood

The only differential estimate used here is a uniform Lipschitz bound in the
horizontal direction.  The vertical estimate follows from the fundamental
theorem of calculus and Young's inequality.  There is no monotonicity theorem
or compactness theorem for maps in this argument.
-/

public section

open Set Filter MeasureTheory
open scoped Interval

namespace JainFirst.Floer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Away from a neighbourhood of the intersection of two closed sets in a
compact region, a point has a uniform positive distance from at least one set. -/
theorem compact_pair_escape_distance {K S₀ S₁ U : Set F}
    (hK : IsCompact K) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hne₀ : S₀.Nonempty) (hne₁ : S₁.Nonempty)
    (hU : IsOpen U) (hinter : S₀ ∩ S₁ ⊆ U) :
    ∃ d > 0, ∀ x ∈ K, x ∉ U →
      (∀ y ∈ S₀, d ≤ ‖x - y‖) ∨ (∀ y ∈ S₁, d ≤ ‖x - y‖) := by
  let g : F → ℝ := fun x ↦ max (Metric.infDist x S₀) (Metric.infDist x S₁)
  have hg : Continuous g :=
    (Metric.continuous_infDist_pt S₀).max (Metric.continuous_infDist_pt S₁)
  have hpos : ∀ x ∈ K \ U, 0 < g x := by
    intro x hx
    by_cases hxs : x ∈ S₀
    · have hnot : x ∉ S₁ := fun hxt ↦ hx.2 (hinter ⟨hxs, hxt⟩)
      exact lt_of_lt_of_le ((h₁.notMem_iff_infDist_pos hne₁).1 hnot) (le_max_right _ _)
    · exact lt_of_lt_of_le ((h₀.notMem_iff_infDist_pos hne₀).1 hxs) (le_max_left _ _)
  obtain ⟨d, hd, hbound⟩ := (hK.diff hU).exists_forall_le' hg.continuousOn hpos
  refine ⟨d, hd, fun x hx hxU ↦ ?_⟩
  rcases le_max_iff.1 (hbound x ⟨hx, hxU⟩) with h | h
  · left
    intro y hy
    simpa only [dist_eq_norm] using h.trans (Metric.infDist_le_dist_of_mem (x := x) hy)
  · right
    intro y hy
    simpa only [dist_eq_norm] using h.trans (Metric.infDist_le_dist_of_mem (x := x) hy)

/-- Squared displacement along a subinterval of the unit interval is bounded
by the integral of a majorant for the squared speed. -/
theorem unitInterval_sq_displacement_le {f : ℝ → F} {g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hd : DifferentiableOn ℝ f (Ioo 0 1))
    (hi : IntervalIntegrable g volume 0 1)
    (hbound : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → ‖deriv f t‖ ^ 2 ≤ g t)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖f b - f a‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t := by
  have hg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hbound] with t ht ht'
    exact (sq_nonneg _).trans (ht ht')
  suffices ordered : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      a ≤ b → ‖f b - f a‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t by
    rcases le_total a b with hab | hba
    · exact ordered ha hb hab
    · simpa only [norm_sub_rev] using ordered hb ha hba
  intro a b ha hb hab
  set r := ‖f b - f a‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  by_cases hrz : r = 0
  · rw [hrz, zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_nonneg_of_ae hg
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let B : ℝ → ℝ := fun t ↦ (r ^ 2 + g t) / (2 * r)
  have hBi : IntervalIntegrable B volume 0 1 :=
    (intervalIntegrable_const.add hi).div_const _
  have hB0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] B := by
    filter_upwards [hg] with t ht
    exact div_nonneg (add_nonneg (sq_nonneg r) ht) (by positivity)
  have hBbound : ∀ᵐ t : ℝ, t ∈ Ioo a b → ‖deriv f t‖ ≤ B t := by
    filter_upwards [hbound] with t ht ht'
    have htg := ht ⟨lt_of_le_of_lt ha.1 ht'.1, lt_of_lt_of_le ht'.2 hb.2⟩
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).2
    nlinarith [sq_nonneg (r - ‖deriv f t‖)]
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hI' : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha.1 hb.2
  have hsub : IntervalIntegrable B volume a b :=
    hBi.mono_set (by simpa only [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hI)
  have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (hc.mono hI) (hd.mono hI') hBbound hsub
  have hmono : (∫ t in a..b, B t) ≤ ∫ t in (0 : ℝ)..1, B t :=
    intervalIntegral.integral_mono_interval ha.1 hab hb.2 hB0 hBi
  have hvalue : (∫ t in (0 : ℝ)..1, B t) =
      (r ^ 2 + ∫ t in (0 : ℝ)..1, g t) / (2 * r) := by
    simp only [B, intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hle : r ≤ (r ^ 2 + ∫ t in (0 : ℝ)..1, g t) / (2 * r) := by
    exact (hFTC.trans hmono).trans_eq hvalue
  have hmul := (le_div_iff₀ (by positivity : 0 < 2 * r)).1 hle
  nlinarith

/-- A strip which reaches distance `d` from one of its boundary conditions
has a definite energy. The density is the actual integrable function `e`;
the conclusion uses its integral on the whole infinite strip. -/
theorem strip_escape_energy_le {u : ℝ × ℝ → F} {e : ℝ × ℝ → ℝ}
    {S : Set F} {A b d L s₀ t₀ j : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hL : 0 < L) (hsmall : b ≤ d ^ 2 / 8)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hj : j ∈ Icc (0 : ℝ) 1)
    (hboundary : ∀ s, u (s, j) ∈ S)
    (hsep : ∀ x ∈ S, d ≤ ‖u (s₀, t₀) - x‖)
    (hhor : ∀ s, ‖u (s, t₀) - u (s₀, t₀)‖ ≤ L * |s - s₀|)
    (hc : ∀ s, ContinuousOn (fun t ↦ u (s, t)) (Icc 0 1))
    (hdiff : ∀ s, DifferentiableOn ℝ (fun t ↦ u (s, t)) (Ioo 0 1))
    (hderiv : ∀ s t, t ∈ Ioo (0 : ℝ) 1 →
      ‖deriv (fun t ↦ u (s, t)) t‖ ^ 2 ≤ A * e (s, t) + b)
    (he : Integrable e (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))))
    (henn : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → 0 ≤ e (s, t)) :
    d ^ 3 / (8 * A * L) ≤ ∫ z, e z ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let r := d / (2 * L)
  have hr : 0 < r := div_pos hd (by positivity)
  have hrL : L * r = d / 2 := by dsimp [r]; field_simp
  let slice : ℝ → ℝ := fun s ↦ ∫ t in Ioo (0 : ℝ) 1, e (s, t)
  have hsi : Integrable slice := he.integral_prod_left
  have hsnn (s : ℝ) : 0 ≤ slice s :=
    integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun t ht ↦ henn s t ht))
  have hdis (s : ℝ) (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
      d / 2 ≤ ‖u (s, t₀) - u (s, j)‖ := by
    have habs : |s - s₀| ≤ r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hhor' : ‖u (s₀, t₀) - u (s, t₀)‖ ≤ d / 2 := by
      rw [norm_sub_rev]
      exact (hhor s).trans ((mul_le_mul_of_nonneg_left habs hL.le).trans_eq hrL)
    have htri := norm_sub_le_norm_sub_add_norm_sub (u (s₀, t₀)) (u (s, t₀)) (u (s, j))
    have hsep' := hsep _ (hboundary s)
    linarith
  have hsbound : ∀ᵐ s : ℝ, s ∈ Icc (s₀ - r) (s₀ + r) →
      d ^ 2 / (8 * A) ≤ slice s := by
    filter_upwards [he.prod_right_ae] with s hst hs
    have hsti : IntervalIntegrable (fun t ↦ e (s, t)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hst
    have hsp := unitInterval_sq_displacement_le (hc s) (hdiff s)
      ((hsti.const_mul A).add intervalIntegrable_const)
      (ae_of_all _ fun t ht ↦ hderiv s t ht) hj ht₀
    have hvalue : (∫ t in (0 : ℝ)..1, A * e (s, t) + b) = A * slice s + b := by
      rw [intervalIntegral.integral_add (hsti.const_mul A) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, slice]
    rw [hvalue] at hsp
    apply (div_le_iff₀ (by positivity : 0 < 8 * A)).2
    have hdist := hdis s hs
    have hsquare : d ^ 2 / 4 ≤ ‖u (s, t₀) - u (s, j)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u (s, t₀) - u (s, j)‖ - d / 2)]
    nlinarith
  have hab : s₀ - r ≤ s₀ + r := by linarith
  have hint := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ d ^ 2 / (8 * A))
      volume (s₀ - r) (s₀ + r)) hsi.intervalIntegrable
    ((ae_restrict_iff' measurableSet_Icc).2 hsbound)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_of_le hab] at hint
  calc
    d ^ 3 / (8 * A * L) = ((s₀ + r) - (s₀ - r)) * (d ^ 2 / (8 * A)) := by
      dsimp [r]
      field_simp
      ring
    _ ≤ ∫ s in Ioc (s₀ - r) (s₀ + r), slice s := by
      simpa only [smul_eq_mul] using hint
    _ ≤ ∫ s, slice s := setIntegral_le_integral hsi (ae_of_all _ hsnn)
    _ = ∫ z, e z ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (integral_prod e he).symm

end JainFirst.Floer
