module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Scalar multiples of a fixed smooth function converge, together with all
available derivatives, uniformly on each compact subset of a regular domain. -/

@[expose] public noncomputable section

open Filter Set Topology

namespace JainFirst.Pairwise

section Uniform

variable {A F : Type*} [TopologicalSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scalar convergence gives uniform convergence on compact sets for a fixed
continuous function. No bound on the scalar sequence is supplied as an input. -/
theorem tendstoUniformlyOn_scalar_of_isCompact {c : ℕ → ℝ} {a : ℝ}
    (hc : Tendsto c atTop (𝓝 a)) {K : Set A} (hK : IsCompact K)
    {g : A → F} (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun n x ↦ c n • g x) (fun x ↦ a • g x) atTop K := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg
  have hdiff : Tendsto (fun n ↦ a-c n) atTop (𝓝 (a-a)) :=
    tendsto_const_nhds.sub hc
  have ht : Tendsto (fun n ↦ ‖a-c n‖ * (max B 0 + 1)) atTop (𝓝 0) := by
    simpa using (hdiff.norm.mul_const (max B 0 + 1))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn x hx
  rw [dist_eq_norm,← sub_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left
    ((hB x hx).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)))
    (norm_nonneg _)).trans_lt hn

end Uniform

section Derivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scalar convergence controls every derivative through the stated order,
including derivatives taken within a domain with boundary. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_scalar {c : ℕ → ℝ} {a : ℝ}
    (hc : Tendsto c atTop (𝓝 a)) {s : Set E} (hs : UniqueDiffOn ℝ s)
    {n k : ℕ} (hk : k ≤ n) {g : E → F} (hg : ContDiffOn ℝ n g s)
    {K : Set E} (hKs : K ⊆ s) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k (c m • g) s)
      (iteratedFDerivWithin ℝ k (a • g) s) atTop K := by
  have hgk : ContDiffOn ℝ k g s := hg.of_le (by exact_mod_cast hk)
  have hd : ContinuousOn (iteratedFDerivWithin ℝ k g s) K :=
    (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hs).mono hKs
  have hu := tendstoUniformlyOn_scalar_of_isCompact hc hK hd
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with m hm x hx
  rw [iteratedFDerivWithin_const_smul_apply (hgk x (hKs hx)) hs (hKs hx),
    iteratedFDerivWithin_const_smul_apply (hgk x (hKs hx)) hs (hKs hx)]
  exact hm x hx

end Derivatives

end JainFirst.Pairwise
