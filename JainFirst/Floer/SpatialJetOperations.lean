module

public import JainFirst.Floer.SpatialJetComposition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Order.Filter.Finite

/-! Smooth coordinate changes and algebraic combinations of compact-uniform spatial jets. -/

open Filter Function Set
open scoped BigOperators ContDiff Topology

public noncomputable section

namespace JainFirst.Floer

variable {κ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter κ} {S K : Set E}

/-- A fixed smooth map preserves compact-uniform within-source jet convergence. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed
    (hS : UniqueDiffOn ℝ S) (hK : IsCompact K) (hKS : K ⊆ S)
    {U : Set F} (hU : IsOpen U) {g : F → G} (hg : ContDiffOn ℝ ∞ g U)
    {f : κ → E → F} {f₀ : E → F} (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hf₀U : MapsTo f₀ K U)
    (hfU : ∀ᶠ k in l, MapsTo (f k) K U)
    (hf : ∀ᶠ k in l, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (f k) S x)
    (hJet : ∀ j, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (f k) S)
      (iteratedFDerivWithin ℝ j f₀ S) l K) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (g ∘ f k) S)
      (iteratedFDerivWithin ℝ r (g ∘ f₀) S) l K := by
  refine tendstoUniformlyOn_iteratedFDerivWithin_comp (g := fun _ ↦ g) (L := U)
    hS hU.uniqueDiffOn hK hKS Subset.rfl hf₀ hg hf₀U (fun x hx ↦ ?_)
    hfU ?_ hf (.of_forall fun _ ↦ hg) hJet (fun j ↦ ?_) r
  · exact (hf₀ x (hKS hx)).continuousWithinAt.eventually (hU.mem_nhds (hf₀U hx))
  · filter_upwards [hfU, hf] with k hu hd x hx
    exact (hd x hx).continuousWithinAt.eventually (hU.mem_nhds (hu hx))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

/-- Pairing two families preserves convergence of all their actual within-source differentials. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_prodMk
    (hS : UniqueDiffOn ℝ S) (hKS : K ⊆ S)
    {f : κ → E → F} {g : κ → E → G} {f₀ : E → F} {g₀ : E → G}
    (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hg₀ : ContDiffOn ℝ ∞ g₀ S)
    (hfg : ∀ᶠ k in l, ∀ x ∈ K,
      ContDiffWithinAt ℝ ∞ (f k) S x ∧ ContDiffWithinAt ℝ ∞ (g k) S x)
    (hfJet : ∀ j, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (f k) S)
      (iteratedFDerivWithin ℝ j f₀ S) l K)
    (hgJet : ∀ j, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (g k) S)
      (iteratedFDerivWithin ℝ j g₀ S) l K) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (fun x ↦ (f k x, g k x)) S)
      (iteratedFDerivWithin ℝ r (fun x ↦ (f₀ x, g₀ x)) S) l K := by
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin r ↦ E) F G
  have hPair : TendstoUniformlyOn
      (fun k x ↦ (iteratedFDerivWithin ℝ r (f k) S x, iteratedFDerivWithin ℝ r (g k) S x))
      (fun x ↦ (iteratedFDerivWithin ℝ r f₀ S x, iteratedFDerivWithin ℝ r g₀ S x)) l K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hfJet r) ε hε,
      Metric.tendstoUniformlyOn_iff.1 (hgJet r) ε hε] with k hfk hgk x hx
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hfk x hx, hgk x hx⟩
  have h := L.isometry.uniformContinuous.comp_tendstoUniformlyOn hPair
  refine (h.congr ?_).congr_right ?_
  · filter_upwards [hfg] with k hk x hx
    have hd := iteratedFDerivWithin_prodMk (hk x hx).1 (hk x hx).2 hS (hKS hx) (i := r) (by simp)
    exact hd.symm
  · intro x hx
    exact (iteratedFDerivWithin_prodMk (hf₀ x (hKS hx)) (hg₀ x (hKS hx)) hS (hKS hx) (i := r) (by simp)).symm

/-- All-order pullback calculations can multiply by a moving scalar factor. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_smul
    (hS : UniqueDiffOn ℝ S) (hK : IsCompact K) (hKS : K ⊆ S)
    {f : κ → E → ℝ} {g : κ → E → F} {f₀ : E → ℝ} {g₀ : E → F}
    (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hg₀ : ContDiffOn ℝ ∞ g₀ S)
    (hfg : ∀ᶠ k in l, ∀ x ∈ K,
      ContDiffWithinAt ℝ ∞ (f k) S x ∧ ContDiffWithinAt ℝ ∞ (g k) S x)
    (hfJet : ∀ j, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (f k) S)
      (iteratedFDerivWithin ℝ j f₀ S) l K)
    (hgJet : ∀ j, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (g k) S)
      (iteratedFDerivWithin ℝ j g₀ S) l K) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (fun x ↦ f k x • g k x) S)
      (iteratedFDerivWithin ℝ r (fun x ↦ f₀ x • g₀ x) S) l K := by
  refine tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed hS hK hKS isOpen_univ
    ((contDiff_fst.smul contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × F ↦ p.1 • p.2)).contDiffOn)
    (hf₀.prodMk hg₀) (mapsTo_univ _ _) (.of_forall fun _ ↦ mapsTo_univ _ _) ?_
    (fun j ↦ tendstoUniformlyOn_iteratedFDerivWithin_prodMk hS hKS hf₀ hg₀ hfg hfJet hgJet j) r
  exact hfg.mono fun _ hk x hx ↦ (hk x hx).1.prodMk (hk x hx).2

/-- Finite sums of fixed-index families preserve compact-uniform limits of within-source jets. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_finsetSum {ι : Type*} (s : Finset ι)
    (hS : UniqueDiffOn ℝ S) (hKS : K ⊆ S) (f : ι → κ → E → F) (g : ι → E → F)
    (hf : ∀ᶠ k in l, ∀ i ∈ s, ∀ x ∈ K, ContDiffWithinAt ℝ ∞ (f i k) S x)
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (g i) S) (r : ℕ)
    (hJet : ∀ i ∈ s, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (f i k) S)
      (iteratedFDerivWithin ℝ r (g i) S) l K) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (fun x ↦ ∑ i ∈ s, f i k x) S)
      (iteratedFDerivWithin ℝ r (fun x ↦ ∑ i ∈ s, g i x) S) l K := by
  have hSum : TendstoUniformlyOn (fun k x ↦ ∑ i ∈ s, iteratedFDerivWithin ℝ r (f i k) S x)
      (fun x ↦ ∑ i ∈ s, iteratedFDerivWithin ℝ r (g i) S x) l K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ := ε / ((s.card : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have h := (eventually_all_finset s).2 (fun i hi ↦ Metric.tendstoUniformlyOn_iff.1 (hJet i hi) δ hδ)
    filter_upwards [h] with k hk x hx
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, ‖iteratedFDerivWithin ℝ r (g i) S x - iteratedFDerivWithin ℝ r (f i k) S x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum (fun i hi ↦ by
        rw [← dist_eq_norm]
        exact (hk i hi x hx).le)
      _ < ε := by
        simp only [Finset.sum_const, nsmul_eq_mul, δ, ← mul_div_assoc]
        rw [div_lt_iff₀ (by positivity : 0 < (s.card : ℝ) + 1)]
        nlinarith
  refine (hSum.congr ?_).congr_right ?_
  · filter_upwards [hf] with k hk x hx
    exact (iteratedFDerivWithin_fun_sum_apply hS (hKS hx)
      (fun i hi ↦ (hk i hi x hx).of_le (by simp))).symm
  · intro x hx
    exact (iteratedFDerivWithin_fun_sum_apply hS (hKS hx)
      (fun i hi ↦ (hg i hi x (hKS hx)).of_le (by simp))).symm

end JainFirst.Floer

