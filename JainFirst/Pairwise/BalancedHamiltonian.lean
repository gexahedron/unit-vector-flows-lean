module

public import JainFirst.Pairwise.ScalarMaximum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

/-!
# Elementary certificates for the balanced local Hamiltonian

The original-PDE and Sobolev-completion adapters are not asserted here.
This file proves the new positive-maximum estimate, its infinite-strip
consequence for the transformed equation, the Hamiltonian reaction identity,
and the exact scalar gauge's derivative and first-jet intertwining identity.
The maximum and compactness arguments reuse the repository's existing ordinary
strip module `JainFirst.Pairwise.ScalarMaximum`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Simplification12

open JainFirst.Pairwise

theorem sin_mul_cos_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x * Real.cos x ≤ x := by
  have h := Real.sin_le (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hx)
  rw [Real.sin_two_mul] at h
  linarith

theorem balanced_hamiltonian_reaction (ε q p : ℝ) :
    (-ε * Real.cos q * Real.cos p) * (-ε * Real.cos q * Real.sin p) -
        (ε * Real.sin q * Real.sin p) * (-ε * Real.sin q * Real.cos p) =
      ε ^ 2 * Real.sin p * Real.cos p := by
  calc
    _ = ε ^ 2 * (Real.sin q ^ 2 + Real.cos q ^ 2) * Real.sin p * Real.cos p := by
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem dd_barrier_bounds {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < quadraticBarrier 1 1 t ∧ quadraticBarrier 1 1 t ≤ 5 / 4 := by
  refine ⟨(quadraticBarriers_positive ht).1, ?_⟩
  dsimp [quadraticBarrier]
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- At a positive maximum, the concave DD barrier absorbs the new bounded
reaction term. `κ = ε²` in the local Hamiltonian application. -/
theorem no_positive_local_max_sin_reaction
    {v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {weight driftS driftT κ : ℝ}
    (hm : IsLocalMax v p) (hc : ContinuousAt v p)
    (hw : 0 < weight) (hwupper : weight ≤ 5 / 4)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1) (hv : 0 < v p)
    (hop : weight * (deriv (deriv (fun s => v (s, p.2))) p.1 +
                    deriv (deriv (fun t => v (p.1, t))) p.2) +
      driftS * deriv (fun s => v (s, p.2)) p.1 +
      driftT * deriv (fun t => v (p.1, t)) p.2 - 2 * v p +
      κ * (Real.sin (weight * v p) * Real.cos (weight * v p)) = 0) : False := by
  have hs : IsLocalMax (fun s => v (s, p.2)) p.1 :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hm
  have ht : IsLocalMax (fun t => v (p.1, t)) p.2 :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hm
  have hcs : ContinuousAt (fun s => v (s, p.2)) p.1 :=
    hc.comp (continuousAt_id.prodMk continuousAt_const)
  have hct : ContinuousAt (fun t => v (p.1, t)) p.2 :=
    hc.comp (continuousAt_const.prodMk continuousAt_id)
  have hss := localMax_second_deriv_nonpos hs hcs
  have htt := localMax_second_deriv_nonpos ht hct
  rw [hs.deriv_eq_zero, ht.deriv_eq_zero, mul_zero, mul_zero, add_zero, add_zero] at hop
  have hLap := mul_nonpos_of_nonneg_of_nonpos hw.le (add_nonpos hss htt)
  have hReact := mul_le_mul_of_nonneg_left (sin_mul_cos_le (mul_pos hw hv).le) hκ
  have hκv := mul_le_mul_of_nonneg_right hκupper (mul_pos hw hv).le
  have hwv := mul_le_mul_of_nonneg_right hwupper hv.le
  linarith

/-- The transformed DD equation has no positive solution decaying at the
ends. The quotient-product adapter remains an ordinary calculus step. -/
theorem strip_nonpos_of_sin_reaction
    {v : ℝ × ℝ → ℝ} {driftS driftT : ℝ × ℝ → ℝ} {κ : ℝ}
    (hc : ContinuousOn v closedStrip)
    (hbottom : ∀ s, v (s, 0) ≤ 0) (htop : ∀ s, v (s, 1) ≤ 0)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → v (s, t) ≤ η)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      quadraticBarrier 1 1 p.2 *
          (deriv (deriv (fun s => v (s, p.2))) p.1 +
           deriv (deriv (fun t => v (p.1, t))) p.2) +
        driftS p * deriv (fun s => v (s, p.2)) p.1 +
        driftT p * deriv (fun t => v (p.1, t)) p.2 - 2 * v p +
        κ * (Real.sin (quadraticBarrier 1 1 p.2 * v p) *
             Real.cos (quadraticBarrier 1 1 p.2 * v p)) = 0) :
    ∀ p ∈ closedStrip, v p ≤ 0 := by
  apply strip_nonpos_of_local_max hc hbottom htop htail
  intro p h0 h1 hm
  by_contra hn
  have hv : 0 < v p := lt_of_not_ge hn
  have hvc : ContinuousAt v p := hc.continuousAt
    (prod_mem_nhds univ_mem (Icc_mem_nhds h0 h1))
  obtain ⟨hw, hwu⟩ := dd_barrier_bounds ⟨h0.le, h1.le⟩
  exact no_positive_local_max_sin_reaction hm hvc hw hwu hκ hκupper hv (hop p h0 h1)

def scalarGauge (ε : ℝ) (Q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (Q s) / Real.cosh (ε * s)

theorem scalarGauge_pos (ε : ℝ) (Q : ℝ → ℝ) (s : ℝ) :
    0 < scalarGauge ε Q s :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem cosh_exp_abs_bounds (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  have he : Real.cosh x = (Real.exp |x| + Real.exp (-|x|)) / 2 := by
    rw [← Real.cosh_abs x, Real.cosh_eq]
  have hp := Real.exp_pos (-|x|)
  have hm := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg x))
  rw [he]
  constructor <;> linarith

/-- A bounded difference from the absolute-value primitive gives uniform
upper and lower multiplier bounds. No asymptotic theorem is used. -/
theorem scalarGauge_bounds {ε C s : ℝ} {Q : ℝ → ℝ}
    (hlower : -C ≤ Q s - |ε * s|) (hupper : Q s - |ε * s| ≤ 0) :
    Real.exp (-C) ≤ scalarGauge ε Q s ∧ scalarGauge ε Q s ≤ 2 := by
  obtain ⟨hl, hu⟩ := cosh_exp_abs_bounds (ε * s)
  have hc := Real.cosh_pos (ε * s)
  change Real.exp (-C) ≤ Real.exp (Q s) / Real.cosh (ε * s) ∧
    Real.exp (Q s) / Real.cosh (ε * s) ≤ 2
  constructor
  · apply (le_div_iff₀ hc).mpr
    calc
      Real.exp (-C) * Real.cosh (ε * s) ≤ Real.exp (-C) * Real.exp |ε * s| :=
        mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = Real.exp (-C + |ε * s|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Q s) := Real.exp_le_exp.mpr (by linarith)
  · apply (div_le_iff₀ hc).mpr
    have h := Real.exp_le_exp.mpr (show Q s ≤ |ε * s| by linarith)
    linarith

/-- Exact logarithmic derivative of the positive multiplier. -/
theorem scalarGauge_hasDerivAt {ε s q₀ : ℝ} {Q : ℝ → ℝ}
    (hQ : HasDerivAt Q q₀ s) :
    HasDerivAt (scalarGauge ε Q)
      (scalarGauge ε Q s * (q₀ - ε * Real.tanh (ε * s))) s := by
  have hm : HasDerivAt (fun r : ℝ => ε * r) ε s := by
    simpa using (hasDerivAt_id s).const_mul ε
  have hc : HasDerivAt (fun r : ℝ => Real.cosh (ε * r))
      (Real.sinh (ε * s) * ε) s :=
    (Real.hasDerivAt_cosh (ε * s)).comp s hm
  have h := hQ.exp.div hc (Real.cosh_pos (ε * s)).ne'
  convert h using 1
  · rfl
  · dsimp [scalarGauge]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp

/-- The algebraic first-jet identity includes both real components and the
ordinary `t` derivative; it is not a periodic-boundary assertion. -/
theorem scalar_gauge_first_jet
    (g g' q₀ c a b a_s b_s a_t b_t : ℝ)
    (hg : g' = g * (q₀ - c)) :
    (g' * a + g * a_s - g * b_t + c * (g * a),
     g' * b + g * b_s + g * a_t + c * (g * b)) =
      (g * (a_s - b_t + q₀ * a), g * (b_s + a_t + q₀ * b)) := by
  rw [hg]
  congr 1 <;> ring

/-- Pointwise first-derivative estimate used for the bounded multiplier
on the full first-jet Sobolev norm. -/
theorem scalar_gauge_derivative_bound {g g' q₀ c ε : ℝ}
    (hg : g' = g * (q₀ - c)) (hgpos : 0 ≤ g)
    (hq : |q₀| ≤ ε) (hc : |c| ≤ ε) : |g'| ≤ 2 * ε * g := by
  rw [hg, abs_mul, abs_of_nonneg hgpos]
  have hdiff : |q₀ - c| ≤ 2 * ε :=
    (abs_sub q₀ c).trans (by linarith)
  have h := mul_le_mul_of_nonneg_left hdiff hgpos
  nlinarith

end JainFirst.Simplification12
