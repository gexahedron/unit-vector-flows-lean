module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Compact-uniform limits of spatial jets commute with composition. -/

open Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer

private theorem tendsto_eval_of_uniformlyOn {κ X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {l : Filter κ} {K : Set X} {u : κ → X → Y} {v : X → Y} (hu : TendstoUniformlyOn u v l K)
    {x : X} (hx : x ∈ K) (hv : ContinuousWithinAt v K x) :
    Tendsto (fun q : κ × X ↦ u q.1 q.2) (l ×ˢ 𝓝[K] x) (𝓝 (v x)) :=
  (hv.tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hu.tendstoLocallyUniformlyOn x hx)

/-- The stable composition law for source-within jets. The intermediate control set `L`
only needs to contain the evaluation points. The neighborhood hypotheses ensure the derivatives use
the actual domains of the two functions at those points. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp
    {κ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter κ} {S K : Set E} {T L : Set F} {f : κ → E → F} {f₀ : E → F}
    {g : κ → F → G} {g₀ : F → G}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hK : IsCompact K) (hKS : K ⊆ S) (hLT : L ⊆ T)
    (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hg₀ : ContDiffOn ℝ ∞ g₀ T)
    (hf₀L : MapsTo f₀ K L) (hf₀T : ∀ x ∈ K, ∀ᶠ z in 𝓝[S] x, f₀ z ∈ T)
    (hfL : ∀ᶠ k in l, MapsTo (f k) K L)
    (hfT : ∀ᶠ k in l, ∀ x ∈ K, ∀ᶠ z in 𝓝[S] x, f k z ∈ T)
    (hf : ∀ᶠ k in l, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (f k) S x)
    (hg : ∀ᶠ k in l, ∀ y ∈ L, ContDiffWithinAt ℝ ∞ (g k) T y)
    (hfJet : ∀ n, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ n (f k) S)
      (iteratedFDerivWithin ℝ n f₀ S) l K)
    (hgJet : ∀ n, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ n (g k) T)
      (iteratedFDerivWithin ℝ n g₀ T) l L) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (g k ∘ f k) S)
      (iteratedFDerivWithin ℝ r (g₀ ∘ f₀) S) l K := by
  have hfValue : TendstoUniformlyOn f f₀ l K := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hfJet 0
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let u := l ×ˢ 𝓝[K] x
  have hxK : ∀ᶠ q : κ × E in u, q.2 ∈ K := tendsto_snd.eventually self_mem_nhdsWithin
  have hfMem : ∀ᶠ q : κ × E in u, f q.1 q.2 ∈ L := by
    filter_upwards [tendsto_fst.eventually hfL, hxK] with q hq hqx
    exact hq hqx
  have hfEval : Tendsto (fun q : κ × E ↦ f q.1 q.2) u (𝓝[L] (f₀ x)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_eval_of_uniformlyOn hfValue hx ((hf₀.continuousOn.mono hKS) x hx), hfMem⟩
  have hF (n : ℕ) : Tendsto (fun q : κ × E ↦ ftaylorSeriesWithin ℝ (f q.1) S q.2 n) u
      (𝓝 (ftaylorSeriesWithin ℝ f₀ S x n)) :=
    tendsto_eval_of_uniformlyOn (hfJet n) hx
      (((hf₀.continuousOn_iteratedFDerivWithin (by simp) hS).mono hKS) x hx)
  have hG (n : ℕ) : Tendsto (fun q : κ × E ↦ ftaylorSeriesWithin ℝ (g q.1) T (f q.1 q.2) n) u
      (𝓝 (ftaylorSeriesWithin ℝ g₀ T (f₀ x) n)) := by
    have h := (tendstoUniformlyOn_iff_tendsto.1 (hgJet n)).comp
      (tendsto_fst.prodMk (tendsto_principal.2 hfMem))
    have hc := ((hg₀.continuousOn_iteratedFDerivWithin (m := n) (by simp) hT).mono hLT)
      (f₀ x) (hf₀L hx)
    exact (hc.tendsto.comp hfEval).congr_uniformity h
  have hBase := iteratedFDerivWithin_comp_of_eventually_mem (hg₀ _ (hLT (hf₀L hx)))
    (hf₀ x (hKS hx)) hT hS (hKS hx) (hf₀T x hx) (i := r) (by simp)
  have hcomp : Tendsto (fun q : κ × E ↦ iteratedFDerivWithin ℝ r (g q.1 ∘ f q.1) S q.2) u
      (𝓝 (iteratedFDerivWithin ℝ r (g₀ ∘ f₀) S x)) := by
    rw [hBase]
    apply Tendsto.congr' _ (Filter.Tendsto.taylorComp (fun n _ ↦ hG n) (fun n _ _ ↦ hF n))
    filter_upwards [hxK, hfMem, tendsto_fst.eventually hf, tendsto_fst.eventually hg,
      tendsto_fst.eventually hfT] with q hqx hqm hqf hqg hqT
    exact (iteratedFDerivWithin_comp_of_eventually_mem (hqg _ hqm) (hqf _ hqx) hT hS
      (hKS hqx) (hqT _ hqx) (i := r) (by simp)).symm
  have h₀Comp : ContDiffWithinAt ℝ ∞ (g₀ ∘ f₀) S x :=
    (hg₀ _ (hLT (hf₀L hx))).comp_of_preimage_mem_nhdsWithin x (hf₀ x (hKS hx)) (hf₀T x hx)
  have h₀Jet : ContinuousWithinAt (iteratedFDerivWithin ℝ r (g₀ ∘ f₀) S) K x := by
    exact (h₀Comp.continuousWithinAt_iteratedFDerivWithin hS (by simp) (hKS hx)).mono hKS
  exact ((h₀Jet.tendsto.comp tendsto_snd).prodMk_nhds hcomp).mono_right (nhds_le_uniformity _)

end JainFirst.Floer

