module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! A simple real incidence persists under compact-uniform value and
first derivative convergence without differentiating in the sequence parameter. -/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- On one fixed smaller interval about a simple zero, every sufficiently
close function has exactly one zero, in the open interval. -/
theorem eventually_unique_real_incidence_of_uniformC1 {f₀ : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {a r : ℝ}
    (hr : 0 < r) (hzero : f₀ a = 0) (hder : deriv f₀ a ≠ 0)
    (hC : ContinuousAt (deriv f₀) a) (h₀ : ∀ x ∈ Icc (a - r) (a + r), DifferentiableAt ℝ f₀ x)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ Icc (a - r) (a + r), DifferentiableAt ℝ (f n) x)
    (hv : TendstoUniformlyOn f f₀ atTop (Icc (a - r) (a + r)))
    (hd : TendstoUniformlyOn (fun n ↦ deriv (f n)) (deriv f₀) atTop (Icc (a - r) (a + r))) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ᶠ n in atTop, ∃! x, x ∈ Ioo (a - ρ) (a + ρ) ∧ f n x = 0 := by
  let k : ℝ := (deriv f₀ a)⁻¹
  have hk : k ≠ 0 := inv_ne_zero hder
  let L := ContinuousLinearMap.mul ℝ ℝ k
  let g₀ : ℝ → ℝ := fun x ↦ k * f₀ x
  let g (n : ℕ) : ℝ → ℝ := fun x ↦ k * f n x
  let b₀ : ℝ → ℝ := fun x ↦ k * deriv f₀ x
  let b (n : ℕ) : ℝ → ℝ := fun x ↦ k * deriv (f n) x
  let I := Icc (a - r) (a + r)
  have hgal : TendstoUniformlyOn g g₀ atTop I := L.uniformContinuous.comp_tendstoUniformlyOn hv
  have hball : TendstoUniformlyOn b b₀ atTop I := L.uniformContinuous.comp_tendstoUniformlyOn hd
  have hb₀ : b₀ a = 1 := inv_mul_cancel₀ hder
  have hbc : ContinuousAt b₀ a := continuousAt_const.mul hC
  have hnear : ∀ᶠ x in 𝓝 a, 1 / 2 < b₀ x :=
    hbc.eventually (Ioi_mem_nhds (by rw [hb₀]; norm_num))
  obtain ⟨ε, hε, hεnear⟩ := Metric.mem_nhds_iff.1 hnear
  let ρ := min r (ε / 2)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρr : ρ ≤ r := min_le_left _ _
  let l := a - ρ
  let u := a + ρ
  let D := Icc l u
  have hl : l < a := sub_lt_self _ hρ
  have hu : a < u := lt_add_of_pos_right _ hρ
  have hlD : l ∈ D := left_mem_Icc.2 (hl.trans hu).le
  have haD : a ∈ D := ⟨hl.le, hu.le⟩
  have huD : u ∈ D := right_mem_Icc.2 (hl.trans hu).le
  have hDI : D ⊆ I := fun x hx ↦ ⟨(sub_le_sub_left hρr _).trans hx.1, hx.2.trans (add_le_add_right hρr _)⟩
  have hbD (x : ℝ) (hx : x ∈ D) : 1 / 2 < b₀ x := by
    apply hεnear
    rw [mem_ball, Real.dist_eq]
    have hA : |x - a| ≤ ρ := abs_le.2 ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    exact hA.trans_lt ((min_le_right _ _).trans_lt (by linarith only [hε]))
  have hg₀C : ContinuousOn g₀ D := fun x hx ↦
    (continuousAt_const.mul (h₀ x (hDI hx)).continuousAt).continuousWithinAt
  have hg₀M : StrictMonoOn g₀ D := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hg₀C
    intro x hx
    rw [show deriv g₀ x = b₀ x from deriv_const_mul k (h₀ x (hDI (interior_subset hx)))]
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans (hbD x (interior_subset hx))
  have hg₀ : g₀ a = 0 := by simp [g₀, hzero]
  have hleft : g₀ l < 0 := (hg₀M hlD haD hl).trans_eq hg₀
  have hright : 0 < g₀ u := hg₀ ▸ hg₀M haD huD hu
  let δ := min (-g₀ l) (g₀ u) / 2
  have hδ : 0 < δ := div_pos (lt_min (neg_pos.2 hleft) hright) (by norm_num)
  have hδL : δ < -g₀ l := (div_lt_self (lt_min (neg_pos.2 hleft) hright) (by norm_num)).trans_le (min_le_left _ _)
  have hδU : δ < g₀ u := (div_lt_self (lt_min (neg_pos.2 hleft) hright) (by norm_num)).trans_le (min_le_right _ _)
  refine ⟨ρ, hρ, hρr, ?_⟩
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hgal δ hδ,
    Metric.tendstoUniformlyOn_iff.1 hball (1 / 4) (by norm_num)] with n hn hV hD
  have hL : g n l < 0 := by
    have h := (abs_lt.1 (show |g₀ l - g n l| < δ by simpa only [Real.dist_eq] using hV l (hDI hlD))).1
    linarith only [h, hδL]
  have hU : 0 < g n u := by
    have h := (abs_lt.1 (show |g₀ u - g n u| < δ by simpa only [Real.dist_eq] using hV u (hDI huD))).2
    linarith only [h, hδU]
  have hCₙ : ContinuousOn (g n) D := fun x hx ↦
    (continuousAt_const.mul (hn x (hDI hx)).continuousAt).continuousWithinAt
  have hMon : StrictMonoOn (g n) D := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCₙ
    intro x hx
    have hxb := hbD x (interior_subset hx)
    have hclose := (abs_lt.1 (show |b₀ x - b n x| < 1 / 4 by
      simpa only [Real.dist_eq] using hD x (hDI (interior_subset hx)))).2
    rw [show deriv (g n) x = b n x from deriv_const_mul k (hn x (hDI (interior_subset hx)))]
    linarith only [hxb, hclose]
  obtain ⟨z, hz, hzval⟩ := intermediate_value_Icc (hl.trans hu).le hCₙ ⟨hL.le, hU.le⟩
  have hzL : l < z := lt_of_le_of_ne hz.1 (fun he ↦ hL.ne (by rwa [he]))
  have hzU : z < u := lt_of_le_of_ne hz.2 (fun he ↦ hU.ne' (by rwa [← he]))
  refine ⟨z, ⟨⟨hzL, hzU⟩, (mul_eq_zero.1 hzval).resolve_left hk⟩, ?_⟩
  intro w hw
  exact hMon.injOn ⟨hw.1.1.le, hw.1.2.le⟩ hz (by
    change k * f n w = g n z
    rw [hw.2, hzval, mul_zero])

end JainFirst.PaperFaithful.Pearl2.Incidence
