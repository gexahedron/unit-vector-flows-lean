module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Gate 3, package G3-E1b (analytic part): precomposition preserves smooth convergence

If `f m → f₀` together with all derivatives within `t`, uniformly on the image `φ '' K` of a
compact set, then `f m ∘ φ → f₀ ∘ φ` together with all derivatives within `s`, uniformly on
`K`, for any smooth `φ` mapping `s` into `t` (both sets with unique derivatives). The proof is
the Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le` applied to `f m - f₀`.

This transports smooth convergence of strip levels from strip coordinates to the disc
coordinates of a level, and from there to every sphere chart (`AllChartMapConverges`).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Nat

namespace JainFirst.Unconditional.Extraction

set_option autoImplicit false

variable {F G V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposition with a smooth map preserves uniform convergence of all derivatives. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp {f : ℕ → G → V} {f₀ : G → V}
    {φ : F → G} {s : Set F} {t : Set G} {K : Set F}
    (hK : IsCompact K) (hKs : K ⊆ s) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hst : MapsTo φ s t) (hφ : ContDiffOn ℝ ∞ φ s)
    (hf : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (f m) t) (hf₀ : ContDiffOn ℝ ∞ f₀ t)
    (hconv : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (f m) t)
      (iteratedFDerivWithin ℝ i f₀ t) atTop (φ '' K)) (k : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (f m ∘ φ) s)
      (iteratedFDerivWithin ℝ k (f₀ ∘ φ) s) atTop K := by
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧
      ∀ i ≤ k, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i φ s x‖ ≤ D := by
    have hb : ∀ i : ℕ, ∃ C, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i φ s x‖ ≤ C := fun i ↦
      hK.exists_bound_of_continuousOn
        ((hφ.continuousOn_iteratedFDerivWithin (by simp) hs).mono hKs)
    choose C hC using hb
    refine ⟨max 1 (∑ i ∈ Finset.range (k + 1), |C i|), le_max_left _ _, fun i hi x hx ↦ ?_⟩
    calc ‖iteratedFDerivWithin ℝ i φ s x‖ ≤ C i := hC i x hx
      _ ≤ |C i| := le_abs_self _
      _ ≤ ∑ j ∈ Finset.range (k + 1), |C j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      _ ≤ _ := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hden : 0 < (k ! : ℝ) * D ^ k + 1 := by positivity
  set δ := ε / ((k ! : ℝ) * D ^ k + 1) with hδdef
  have hδ : 0 < δ := div_pos hε hden
  have hall : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (k + 1), ∀ z ∈ φ '' K,
      dist (iteratedFDerivWithin ℝ i f₀ t z) (iteratedFDerivWithin ℝ i (f m) t z) < δ := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact Metric.tendstoUniformlyOn_iff.1 (hconv i) δ hδ
  filter_upwards [hall, hf] with m hm hfm x hx
  have hxs := hKs hx
  have hdiff : ContDiffOn ℝ ∞ (f m - f₀) t := hfm.sub hf₀
  have heq : iteratedFDerivWithin ℝ k (f m ∘ φ) s x - iteratedFDerivWithin ℝ k (f₀ ∘ φ) s x =
      iteratedFDerivWithin ℝ k ((f m - f₀) ∘ φ) s x := by
    rw [← iteratedFDerivWithin_sub_apply
      (((hfm.comp hφ hst).contDiffWithinAt hxs).of_le (by simp))
      (((hf₀.comp hφ hst).contDiffWithinAt hxs).of_le (by simp)) hs hxs]
    rfl
  have hbound := norm_iteratedFDerivWithin_comp_le hdiff hφ (n := k) (by simp) ht hs hst hxs
    (C := δ) (D := D) (fun i hi ↦ ?_) (fun i hi1 hi ↦ ?_)
  · rw [dist_eq_norm, norm_sub_rev, heq]
    calc ‖iteratedFDerivWithin ℝ k ((f m - f₀) ∘ φ) s x‖ ≤ k ! * δ * D ^ k := hbound
      _ = δ * ((k ! : ℝ) * D ^ k) := by ring
      _ < δ * ((k ! : ℝ) * D ^ k + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := by rw [hδdef, div_mul_cancel₀ _ hden.ne']
  · have hφx : φ x ∈ t := hst hxs
    rw [iteratedFDerivWithin_sub_apply ((hfm.contDiffWithinAt hφx).of_le (by simp))
      ((hf₀.contDiffWithinAt hφx).of_le (by simp)) ht hφx, ← dist_eq_norm, dist_comm]
    exact (hm i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) (φ x) (mem_image_of_mem φ hx)).le
  · exact (hD i hi x hx).trans (le_self_pow₀ hD1 (by omega))

end JainFirst.Unconditional.Extraction
