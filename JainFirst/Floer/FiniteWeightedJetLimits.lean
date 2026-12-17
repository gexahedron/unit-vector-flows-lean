module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Order.Filter.Finite

/-! Finite averaging of spatial jets with weights that depend only on the parameter. -/

public noncomputable section

open Filter Metric Set
open scoped BigOperators ContDiff

namespace JainFirst.Floer

variable {κ ι X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter κ} {K : Set X} (s : Finset ι) (w : κ → ι → ℝ)

/-- A finite convex sum has the common uniform limit of its active terms.
The weights can vary arbitrarily with the sequence parameter. -/
theorem tendstoUniformlyOn_weightedFinset (f : ι → κ → X → F) (g : X → F)
    (hw : ∀ᶠ k in l, (∀ i ∈ s, 0 ≤ w k i) ∧ ∑ i ∈ s, w k i = 1)
    (h : ∀ i ∈ s, ∀ ε > 0, ∀ᶠ k in l, w k i ≠ 0 → ∀ x ∈ K, dist (f i k x) (g x) < ε) :
    TendstoUniformlyOn (fun k x ↦ ∑ i ∈ s, w k i • f i k x) g l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlocal := (eventually_all_finset s).mpr (fun i hi ↦ h i hi (ε / 2) (half_pos hε))
  filter_upwards [hw,hlocal] with k hW hL x hx
  have hMass : (∑ i ∈ s, w k i • g x) = g x := by
    rw [← Finset.sum_smul,hW.2,one_smul]
  rw [dist_comm (g x),dist_eq_norm, show (∑ i ∈ s, w k i • f i k x) - g x =
      ∑ i ∈ s, w k i • (f i k x - g x) by
    simp only [smul_sub,Finset.sum_sub_distrib,hMass]]
  calc
    ‖∑ i ∈ s, w k i • (f i k x - g x)‖ ≤ ∑ i ∈ s, ‖w k i • (f i k x - g x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w k i * (ε / 2) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h0 : w k i = 0
      · simp [h0]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hW.1 i hi),← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hL i hi h0 x hx).le (hW.1 i hi)
    _ = ε / 2 := by rw [← Finset.sum_mul,hW.2,one_mul]
    _ < ε := half_lt_self hε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a fixed source with unique tangents, parameter-only weights also
preserve uniform limits of the within-source differential of every order. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_weightedFinset {S K : Set E}
    (hS : UniqueDiffOn ℝ S) (hK : K ⊆ S) (r : ℕ) (f : ι → κ → E → F) (g : E → F)
    (hw : ∀ᶠ k in l, (∀ i ∈ s, 0 ≤ w k i) ∧ ∑ i ∈ s, w k i = 1)
    (hs : ∀ᶠ k in l, ∀ i ∈ s, w k i ≠ 0 → ∀ x ∈ K, ContDiffWithinAt ℝ r (f i k) S x)
    (h : ∀ i ∈ s, ∀ ε > 0, ∀ᶠ k in l, w k i ≠ 0 → ∀ x ∈ K,
      dist (iteratedFDerivWithin ℝ r (f i k) S x) (iteratedFDerivWithin ℝ r g S x) < ε) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r (fun x ↦ ∑ i ∈ s, w k i • f i k x) S)
      (iteratedFDerivWithin ℝ r g S) l K := by
  refine (tendstoUniformlyOn_weightedFinset s w (fun i k ↦ iteratedFDerivWithin ℝ r (f i k) S)
    (iteratedFDerivWithin ℝ r g S) hw h).congr ?_
  filter_upwards [hs] with k hk x hx
  have hDiff (i : ι) (hi : i ∈ s) :
      ContDiffWithinAt ℝ r (fun y ↦ w k i • f i k y) S x := by
    by_cases h0 : w k i = 0
    · simp only [h0,zero_smul]
      exact contDiffWithinAt_const
    · exact (hk i hi h0 x hx).const_smul _
  rw [iteratedFDerivWithin_fun_sum_apply hS (hK hx) hDiff]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : w k i = 0
  · simp [h0]
  · exact (iteratedFDerivWithin_const_smul_apply
      (hk i hi h0 x hx) hS (hK hx)).symm

end JainFirst.Floer
