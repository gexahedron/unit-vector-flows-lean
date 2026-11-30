module

public import JainFirst.StripCompactnessNeck
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Diagonal cuts between separated strip levels

Convergence at every fixed translated slice and decay of the limiting slices give
uniformly small endpoint data at cuts whose distances from both levels diverge.
The cuts are selected on one strict subsequence. Their separation also diverges.
Confinement of the entire intervening neck in a common chart is a separate issue.
-/

public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V]

private theorem norm_le_sub_add (x y : V) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x - y) y

/-- Fixed-slice convergence at two separated levels gives one strict subsequence
with escaping cuts, diverging neck lengths, and uniform value-plus-speed bounds.
The speed arrays can be instantiated by the actual time derivatives in a common
chart. Only their displayed uniform convergence is used in the selection. -/
theorem exists_separated_neck_cuts
    (u v : ℕ → ℝ × ℝ → V) (left right : ℕ → ℝ)
    (g₀ g₁ h₀ h₁ : ℝ × ℝ → V) (q : ℕ → ℝ)
    (hsep : Tendsto (fun n ↦ right n - left n) atTop atTop)
    (hleft : ∀ k : ℕ, TendstoUniformlyOn
      (fun n t ↦ u n (left n + k, t)) (fun t ↦ g₀ (k, t))
        atTop (Icc (0 : ℝ) 1))
    (hleftv : ∀ k : ℕ, TendstoUniformlyOn
      (fun n t ↦ v n (left n + k, t)) (fun t ↦ h₀ (k, t))
        atTop (Icc (0 : ℝ) 1))
    (hright : ∀ k : ℕ, TendstoUniformlyOn
      (fun n t ↦ u n (right n - k, t)) (fun t ↦ g₁ (-(k : ℝ), t))
        atTop (Icc (0 : ℝ) 1))
    (hrightv : ∀ k : ℕ, TendstoUniformlyOn
      (fun n t ↦ v n (right n - k, t)) (fun t ↦ h₁ (-(k : ℝ), t))
        atTop (Icc (0 : ℝ) 1))
    (hbound₀ : ∀ (k : ℕ) t, t ∈ Icc (0 : ℝ) 1 →
      ‖g₀ (k, t)‖ + ‖h₀ (k, t)‖ ≤ q k)
    (hbound₁ : ∀ (k : ℕ) t, t ∈ Icc (0 : ℝ) 1 →
      ‖g₁ (-(k : ℝ), t)‖ + ‖h₁ (-(k : ℝ), t)‖ ≤ q k)
    (hq : Tendsto q atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (a b : ℕ → ℝ), StrictMono σ ∧
      (∀ n, a n = left (σ n) + n ∧ b n = right (σ n) - n ∧ a n ≤ b n) ∧
      Tendsto (fun n ↦ b n - a n) atTop atTop ∧
      (∀ n, ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u (σ n) (s, t)‖ + ‖v (σ n) (s, t)‖ ≤ q n + 2 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 ≤ q n + 2 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n ↦ q n + 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hgood (k : ℕ) : ∀ᶠ n in atTop,
      3 * (k : ℝ) ≤ right n - left n ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u n (left n + k, t) - g₀ (k, t)‖ < 1 / ((k : ℝ) + 1) ∧
        ‖v n (left n + k, t) - h₀ (k, t)‖ < 1 / ((k : ℝ) + 1) ∧
        ‖u n (right n - k, t) - g₁ (-(k : ℝ), t)‖ < 1 / ((k : ℝ) + 1) ∧
        ‖v n (right n - k, t) - h₁ (-(k : ℝ), t)‖ < 1 / ((k : ℝ) + 1) := by
    filter_upwards [hsep.eventually (eventually_ge_atTop (3 * (k : ℝ))),
      Metric.tendstoUniformlyOn_iff.1 (hleft k) _ (hε k),
      Metric.tendstoUniformlyOn_iff.1 (hleftv k) _ (hε k),
      Metric.tendstoUniformlyOn_iff.1 (hright k) _ (hε k),
      Metric.tendstoUniformlyOn_iff.1 (hrightv k) _ (hε k)] with n hn h₀ h₁ h₂ h₃
    refine ⟨hn, fun t ht ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [dist_eq_norm, norm_sub_rev] using h₀ t ht
    · simpa only [dist_eq_norm, norm_sub_rev] using h₁ t ht
    · simpa only [dist_eq_norm, norm_sub_rev] using h₂ t ht
    · simpa only [dist_eq_norm, norm_sub_rev] using h₃ t ht
  choose N hN using fun k ↦ eventually_atTop.1 (hgood k)
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun n m ↦ max (N (n + 1)) (m + 1))
  have hσN (n : ℕ) : N n ≤ σ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦
    (Nat.lt_succ_self (σ n)).trans_le (le_max_right _ _)
  let a (n : ℕ) : ℝ := left (σ n) + n
  let b (n : ℕ) : ℝ := right (σ n) - n
  have hwidth (n : ℕ) : (n : ℝ) ≤ b n - a n := by
    have h := (hN n (σ n) (hσN n)).1
    dsimp only [a, b]
    linarith
  have hnonneg (n : ℕ) : 0 ≤ q n :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hbound₀ n 0 (by simp))
  have htwo : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have heps (n : ℕ) : 2 / ((n : ℝ) + 1) =
      1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  refine ⟨σ, a, b, hσ, fun n ↦ ⟨rfl, rfl, ?_⟩,
    tendsto_atTop_mono hwidth tendsto_natCast_atTop_atTop, ?_,
    fun n ↦ add_nonneg (hnonneg n) (by positivity), ?_⟩
  · linarith [hwidth n, Nat.cast_nonneg (α := ℝ) n]
  · intro n s hs t ht
    have h := (hN n (σ n) (hσN n)).2 t ht
    rcases mem_insert_iff.1 hs with rfl | hs
    · have hval := norm_le_sub_add (u (σ n) (a n, t)) (g₀ (n, t))
      have hdval := norm_le_sub_add (v (σ n) (a n, t)) (h₀ (n, t))
      have hb := hbound₀ n t ht
      dsimp only [a] at hval hdval ⊢
      rw [heps n]
      linarith [h.1, h.2.1]
    · have hs' : s = b n := mem_singleton_iff.1 hs
      subst s
      have hv₀ := norm_le_sub_add (u (σ n) (b n, t)) (g₁ (-(n : ℝ), t))
      have hv₁ := norm_le_sub_add (v (σ n) (b n, t)) (h₁ (-(n : ℝ), t))
      have hb := hbound₁ n t ht
      dsimp only [b] at hv₀ hv₁ ⊢
      rw [heps n]
      linarith [h.2.2.1, h.2.2.2]
  · simpa only [add_zero] using hq.add htwo

end JainFirst.StripCompactness
