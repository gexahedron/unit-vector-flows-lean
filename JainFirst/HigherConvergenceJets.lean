module

public import JainFirst.HigherConvergenceBasic
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convergence of all within derivatives from local bounds

On a closed convex source with unique within derivatives, local uniform bounds of every
derivative upgrade pointwise convergence of smooth maps to uniform convergence of all jets
on compact sets. The conclusion concerns the entire sequence. A subsequence is used only
inside the uniqueness argument for the first derivative.

The bounds in this file are hypotheses. Qualitative elliptic regularity of individual
solutions does not provide bounds uniform over a sequence.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Local compact bounds for within derivatives give equicontinuity on a closed convex
planar source, including at its boundary. -/
theorem equicontinuousOn_of_compact_within_derivative_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) {u : ℕ → ℂ → F}
    (hu : ∀ n, DifferentiableOn ℝ (u n) S)
    (hbd : ∀ K, IsCompact K → K ⊆ S → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (u n) S z‖ ≤ B) : EquicontinuousOn u S := by
  intro x hx
  let K := S ∩ closedBall x 1
  have hK : IsCompact K := (isCompact_closedBall x 1).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  obtain ⟨B, hB⟩ := hbd K hK inter_subset_left
  have hxK : x ∈ K := ⟨hx, mem_closedBall_self zero_le_one⟩
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  have hnear : ∀ᶠ y in 𝓝[S] x, y ∈ K := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (closedBall_mem_nhds x one_pos)] with y hy hyK
    exact ⟨hy, hyK⟩
  have hlim : Tendsto (fun y : ℂ ↦ max B 0 * dist y x) (𝓝[S] x) (𝓝 0) := by
    have hc : Continuous (fun y : ℂ ↦ max B 0 * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  filter_upwards [hnear, hlim.eventually (gt_mem_nhds hε)] with y hy hyε n
  have h := (hconv.inter (convex_closedBall x 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := u n) (f' := fderivWithin ℝ (u n) S) (C := max B 0)
    (fun z (hz : z ∈ K) ↦ ((hu n z hz.1).hasFDerivWithinAt).mono inter_subset_left)
    (fun z (hz : z ∈ K) ↦ (hB n z hz).trans (le_max_left _ _)) hxK hy
  rw [dist_comm (u n x) (u n y)]
  exact (by simpa only [dist_eq_norm] using h :
    dist (u n y) (u n x) ≤ max B 0 * dist y x).trans_lt hyε

/-- Pointwise convergence and equicontinuity of the within derivatives determine their
limit along the entire sequence. Compact pointwise bounds are enough for extraction. -/
theorem tendstoUniformlyOn_fderivWithin_of_equicontinuity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {u : ℕ → ℂ → F} {v : ℂ → F} (hu : ∀ n, DifferentiableOn ℝ (u n) S)
    (hv : ∀ z ∈ S, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hequi : EquicontinuousOn (fun n ↦ fderivWithin ℝ (u n) S) S)
    (hbd : ∀ z ∈ S, ∃ B, ∀ n, ‖fderivWithin ℝ (u n) S z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) :
    TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (u n) S) (fderivWithin ℝ v S) atTop K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ n in atTop, ∃ z ∈ K,
      ε ≤ dist (fderivWithin ℝ v S z) (fderivWithin ℝ (u n) S z) := by
    simpa only [not_eventually, not_forall, not_lt, exists_prop] using hn
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨ψ, hψ, -, hD⟩ := exists_C1_subseq_of_equicontinuousOn_fderivWithin
    hS hconv huniq (∅ : Finset ℂ) (fun n ↦ hu (φ n))
    (fun z hz ↦ (hv z hz.1).comp hφ.tendsto_atTop)
    (fun z hz ↦ by simpa only [Finset.coe_empty, sdiff_empty, Function.comp_def] using
      (hequi z hz.1).comp φ)
    (fun z hz ↦ by
      obtain ⟨B, hB⟩ := hbd z hz.1
      exact ⟨B, fun n ↦ hB (φ n)⟩)
  simp only [Finset.coe_empty, sdiff_empty] at hD
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hD.mono hKS)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  obtain ⟨z, hz, hbadz⟩ := hφbad (ψ n)
  exact (not_lt_of_ge hbadz) (hn z hz)

private theorem finiteDimensional_multilinear
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (k : ℕ) :
    FiniteDimensional ℝ (ℂ [×k]→L[ℝ] F) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ ℂ F).symm.toLinearEquiv.finiteDimensional
  | succ k ih => exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ ℂ) F).symm.toLinearEquiv.finiteDimensional

/-- Uniform bounds for every within derivative on compact subsets of a closed convex
source upgrade pointwise convergence to compact uniform convergence of every derivative.
No subsequence occurs in the conclusion. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_compact_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {u : ℕ → ℂ → F} {v : ℂ → F} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) S)
    (hv : ∀ z ∈ S, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hbd : ∀ k : ℕ, ∀ K, IsCompact K → K ⊆ S → ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) S z‖ ≤ B) :
    ∀ k : ℕ, ∀ K, IsCompact K → K ⊆ S →
      TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (u n) S)
        (iteratedFDerivWithin ℝ k v S) atTop K := by
  have hdiff (k n : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k (u n) S) S :=
    (hu n).differentiableOn_iteratedFDerivWithin
      (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl k) huniq
  have hequi (k : ℕ) : EquicontinuousOn
      (fun n ↦ iteratedFDerivWithin ℝ k (u n) S) S := by
    apply equicontinuousOn_of_compact_within_derivative_bounds hS hconv (hdiff k)
    intro K hK hKS
    obtain ⟨B, hB⟩ := hbd (k + 1) K hK hKS
    exact ⟨B, fun n z hz ↦ by rw [norm_fderivWithin_iteratedFDerivWithin]; exact hB n z hz⟩
  have hU : ∀ K, IsCompact K → K ⊆ S → TendstoUniformlyOn u v atTop K := by
    intro K hK hKS
    have he0 : EquicontinuousOn u S :=
      ((continuousMultilinearCurryFin0 ℝ ℂ F).symm.isometry.isUniformEmbedding.isUniformInducing
        |>.equicontinuousOn_iff (F := u) (S := S)).2 (hequi 0)
    have heq : Equicontinuous (fun n (z : K) ↦ u n z) :=
      (equicontinuous_restrict_iff _).2 (he0.mono hKS)
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact UniformFun.tendsto_iff_tendstoUniformly.1
      ((heq.tendsto_uniformFun_iff_pi atTop (v ∘ Subtype.val)).2
        (tendsto_pi_nhds.2 fun z ↦ hv z (hKS z.2)))
  intro k
  induction k with
  | zero =>
    intro K hK hKS
    simpa only [iteratedFDerivWithin_zero_eq_comp] using
      (continuousMultilinearCurryFin0 ℝ ℂ F).symm.isometry.uniformContinuous
        |>.comp_tendstoUniformlyOn (hU K hK hKS)
  | succ k ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℂ) F
    have : FiniteDimensional ℝ (ℂ [×k]→L[ℝ] F) := finiteDimensional_multilinear k
    intro K hK hKS
    have hD := tendstoUniformlyOn_fderivWithin_of_equicontinuity hS hconv huniq (hdiff k)
      (fun z hz ↦ (ih {z} (isCompact_singleton) (singleton_subset_iff.2 hz)).tendsto_at
        (mem_singleton z))
      ((L.symm.isometry.isUniformEmbedding.isUniformInducing.equicontinuousOn_iff
        (F := fun n ↦ fderivWithin ℝ (iteratedFDerivWithin ℝ k (u n) S) S)
        (S := S)).2 (hequi (k + 1)))
      (fun z hz ↦ by
        obtain ⟨B, hB⟩ := hbd (k + 1) {z} isCompact_singleton (singleton_subset_iff.2 hz)
        refine ⟨B, fun n ↦ ?_⟩
        rw [norm_fderivWithin_iteratedFDerivWithin]
        exact hB n z (mem_singleton z)) hK hKS
    simpa only [iteratedFDerivWithin_succ_eq_comp_left] using
      L.symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hD

/-- Canonical jets restrict to a subset with unique derivatives when the map is smooth
on the larger domain. This also applies to closed convex windows touching the boundary. -/
theorem iteratedFDerivWithin_restrict_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : Set ℂ} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hST : S ⊆ T)
    {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f T) {x : ℂ} (hx : x ∈ S) (k : ℕ) :
    iteratedFDerivWithin ℝ k f S x = iteratedFDerivWithin ℝ k f T x := by
  exact (((hf.ftaylorSeriesWithin hT).mono hST).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by simp) hS hx).symm

private theorem compact_jet_bound_of_eventual
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {u : ℕ → ℂ → F}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) S) (k : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (hbd : ∃ B, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k (u n) S z‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k (u n) S z‖ ≤ B := by
  classical
  choose b hb using fun n ↦ hK.exists_bound_of_continuousOn
    (((hu n).continuousOn_iteratedFDerivWithin (by simp) hS).mono hKS)
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  let C := ∑ n ∈ Finset.range N, max (b n) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ ↦ le_max_right _ _
  refine ⟨max B 0 + C, fun n z hz ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn z hz).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hC))
  · have hbC : max (b n) 0 ≤ C := Finset.single_le_sum
      (fun i _ ↦ le_max_right (b i) 0) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
    exact (hb n z hz).trans ((le_max_left _ _).trans
      (hbC.trans (le_add_of_nonneg_left (le_max_right _ _))))

/-- Eventual bounds, with a threshold depending on the compact set and derivative order,
already imply compact uniform convergence of every within derivative. Smoothness bounds
the finitely many preceding terms separately at each order. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_eventual_compact_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {u : ℕ → ℂ → F} {v : ℂ → F} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) S)
    (hv : ∀ z ∈ S, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hbd : ∀ k : ℕ, ∀ K, IsCompact K → K ⊆ S →
      ∃ B, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k (u n) S z‖ ≤ B) :
    ∀ k : ℕ, ∀ K, IsCompact K → K ⊆ S →
      TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (u n) S)
        (iteratedFDerivWithin ℝ k v S) atTop K :=
  tendstoUniformlyOn_iteratedFDerivWithin_of_compact_bounds hS hconv huniq hu hv
    (fun k K hK hKS ↦ compact_jet_bound_of_eventual huniq hu k hK hKS (hbd k K hK hKS))

end JainFirst.HigherConvergence
