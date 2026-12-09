module

public import JainFirst.Pairwise.BalancedHamiltonian
public import JainFirst.Pairwise.ScalarBarrierCalculus

/-! The interval version of the balanced sine-reaction barrier. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Simplification12

open JainFirst.Pairwise
set_option backward.isDefEq.respectTransparency false

/-- The original one-dimensional sine-reaction equation admits no positive
solution with nonpositive endpoint values when its coefficient is at most one. -/
theorem balanced_interval_nonpos
    {b : ℝ → ℝ} {κ : ℝ}
    (hc : ContinuousOn b (Icc 0 1))
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 b t)
    (h0 : b 0 ≤ 0) (h1 : b 1 ≤ 0)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1)
    (hop : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv b) t + κ*(Real.sin (b t)*Real.cos (b t))=0) :
    ∀ t ∈ Icc (0 : ℝ) 1, b t ≤ 0 := by
  let φ := quadraticBarrier 1 1
  let q : ℝ → ℝ := fun t ↦ b t / φ t
  have hφ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < φ t := (dd_barrier_bounds ht).1
  have hφc : ContDiff ℝ 2 φ := by
    change ContDiff ℝ 2 (fun t ↦ 1+1*t-t^2)
    fun_prop
  have hqc : ContinuousOn q (Icc 0 1) := hc.div hφc.continuous.continuousOn
    (fun t ht ↦ (hφ t ht).ne')
  have hq0 : q 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0
    (hφ 0 (by constructor <;> norm_num)).le
  have hq1 : q 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1
    (hφ 1 (by constructor <;> norm_num)).le
  intro t ht
  by_contra hn
  have hbpos : 0 < b t := lt_of_not_ge hn
  have hqtpos : 0 < q t := div_pos hbpos (hφ t ht)
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hqc
  have hqpos : 0 < q p := hqtpos.trans_le (hmax ht)
  have hp0 : 0 < p := by
    rcases lt_or_eq_of_le hp.1 with h|h
    · exact h
    · rw [← h] at hqpos
      exact (hq0.not_gt hqpos).elim
  have hp1 : p < 1 := by
    rcases lt_or_eq_of_le hp.2 with h|h
    · exact h
    · rw [h] at hqpos
      exact (hq1.not_gt hqpos).elim
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0,hp1⟩
  have hloc : IsLocalMax q p := hmax.isLocalMax (Icc_mem_nhds hp0 hp1)
  have hdq : ContDiffAt ℝ 2 q p := (h2 p hp').div hφc.contDiffAt (hφ p hp).ne'
  have hq' := hloc.deriv_eq_zero
  have hq'' := localMax_second_deriv_nonpos hloc hdq.continuousAt
  have he : b =ᶠ[𝓝 p] fun r ↦ φ r*q r := by
    filter_upwards [hφc.continuous.continuousAt.eventually_ne (hφ p hp).ne'] with r hr
    dsimp [q]
    exact (mul_div_cancel₀ _ hr).symm
  have hbb := he.deriv.deriv_eq.trans (second_deriv_mul_at hφc.contDiffAt hdq)
  change deriv (deriv b) p = deriv (deriv (quadraticBarrier 1 1)) p * q p +
    2 * deriv (quadraticBarrier 1 1) p * deriv q p + φ p * deriv (deriv q) p at hbb
  rw [quadraticBarrier_second_deriv,hq',mul_zero,add_zero] at hbb
  have hval : b p=φ p*q p := he.self_of_nhds
  have hr := mul_le_mul_of_nonneg_left (sin_mul_cos_le (mul_nonneg (hφ p hp).le hqpos.le)) hκ
  have hκv := mul_le_mul_of_nonneg_right hκupper (mul_nonneg (hφ p hp).le hqpos.le)
  have hwv := mul_le_mul_of_nonneg_right (dd_barrier_bounds hp).2 hqpos.le
  have hLap := mul_nonpos_of_nonneg_of_nonpos (hφ p hp).le hq''
  have heq := hop p hp'
  rw [hbb,hval] at heq
  linarith

/-- Zero endpoint values force a zero solution of the original interval
equation b''+κ sin(b) cos(b)=0 for 0≤κ≤1. -/
theorem balanced_interval_zero
    {b : ℝ → ℝ} {κ : ℝ}
    (hc : ContinuousOn b (Icc 0 1))
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 b t)
    (h0 : b 0=0) (h1 : b 1=0)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1)
    (hop : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv b) t + κ*(Real.sin (b t)*Real.cos (b t))=0) :
    ∀ t ∈ Icc (0 : ℝ) 1, b t=0 := by
  have hle := balanced_interval_nonpos hc h2 h0.le h1.le hκ hκupper hop
  have hn := balanced_interval_nonpos hc.neg (fun t ht ↦ (h2 t ht).neg)
    (by change -b 0 ≤ 0; rw [h0]; norm_num)
    (by change -b 1 ≤ 0; rw [h1]; norm_num) hκ hκupper
    (fun t ht ↦ by
      change deriv (deriv (fun r ↦ -b r)) t + κ*(Real.sin (-b t)*Real.cos (-b t))=0
      simp only [deriv.fun_neg',deriv.fun_neg,Real.sin_neg,Real.cos_neg]
      nlinarith only [hop t ht])
  intro t ht
  exact le_antisymm (hle t ht) (neg_nonpos.mp (hn t ht))

end JainFirst.Simplification12
