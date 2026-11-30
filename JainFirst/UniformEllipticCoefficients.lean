module

public import JainFirst.Floer.DiscAnalysis
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform bounds for the target coefficients

Smooth convergence of structures gives uniform bounds, including the finite prefix, for
every spatial chart derivative on a compact coordinate window. The window and derivative
order determine the bound; it is independent of the index of the structure.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

private theorem uniform_bound_of_uniform_convergence {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] {K : Set X} (hK : IsCompact K) {f : ℕ → X → V} {g : X → V}
    (hf : ∀ n, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (hlim : TendstoUniformlyOn f g atTop K) : ∃ B, ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  have htail : ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ |B| + 1 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hlim) 1 one_pos] with n hn x hx
    have ht := norm_le_norm_add_norm_sub (g x) (f n x)
    rw [← dist_eq_norm] at ht
    linarith [hn x hx, hB x hx, le_abs_self B, dist_comm (f n x) (g x)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  choose b hb using fun n ↦ hK.exists_bound_of_continuousOn (hf n)
  let C := ∑ n ∈ Finset.range N, max (b n) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ ↦ le_max_right _ _
  refine ⟨|B| + 1 + C, fun n x hx ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn x hx).trans (le_add_of_nonneg_right hC)
  · have hbC : max (b n) 0 ≤ C := Finset.single_le_sum
      (fun i _ ↦ le_max_right (b i) 0) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
    exact (hb n x hx).trans ((le_max_left _ _).trans
      (hbC.trans (le_add_of_nonneg_left (by positivity))))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- `StructuresConverge` supplies a bound independent of the sequence index for each
canonical coefficient jet on a compact subset of an extended chart target. -/
theorem StructuresConverge.exists_bound_chart_jets
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (h : StructuresConverge J J₀) (p : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I p).target) (k : ℕ) :
    ∃ B, ∀ n, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ k ((J n).inChart p) (extChartAt I p).target y‖ ≤ B := by
  have hT : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  exact uniform_bound_of_uniform_convergence hK
    (fun n ↦ (((J n).contDiffOn_inChart p).continuousOn_iteratedFDerivWithin
      (by simp) hT.uniqueDiffOn).mono hKT)
    (((J₀.contDiffOn_inChart p).continuousOn_iteratedFDerivWithin
      (by simp) hT.uniqueDiffOn).mono hKT) (h p K hK hKT k)

/-- The same coefficient bounds hold for ordinary Fréchet derivatives, since the target
of an extended chart is open on a boundaryless manifold. -/
theorem StructuresConverge.exists_bound_iteratedFDeriv
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (h : StructuresConverge J J₀) (p : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I p).target) (k : ℕ) :
    ∃ B, ∀ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ k ((J n).inChart p) y‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.exists_bound_chart_jets p hK hKT k
  refine ⟨B, fun n y hy ↦ ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k (isOpen_extChartAt_target p) (hKT hy)]
  exact hB n y hy

end JainFirst.Floer
