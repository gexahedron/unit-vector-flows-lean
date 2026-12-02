module

public import JainFirst.Floer.SpatialJetComposition
public import JainFirst.Unconditional.Extraction.SmallEnergy.FamilyCalculus
import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts
public import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-! Compact-uniform convergence under a fixed source coordinate and coefficient readout. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section FixedPullback

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pull compact-uniform convergence back by fixed source coordinates. Each member
needs to be smooth only near the compact image on which it is tested. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fixed_pullback
    {S K : Set E} {T : Set F} {τ : E → F} {f : ℕ → F → G} {f₀ : F → G}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hK : IsCompact K) (hKS : K ⊆ S)
    (hτ : ContDiffOn ℝ ∞ τ S) (hτT : MapsTo τ S T) (hf₀ : ContDiffOn ℝ ∞ f₀ T)
    (hf : ∀ᶠ i in atTop, ∀ q ∈ τ '' K, ContDiffWithinAt ℝ ∞ (f i) T q)
    (hjet : ∀ j : ℕ, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ j (f i) T)
      (iteratedFDerivWithin ℝ j f₀ T) atTop (τ '' K)) (r : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ r (f i ∘ τ) S)
      (iteratedFDerivWithin ℝ r (f₀ ∘ τ) S) atTop K := by
  have hL : MapsTo τ K (τ '' K) := mapsTo_image _ _
  have hwithin (q : E) (_ : q ∈ K) : ∀ᶠ q' in 𝓝[S] q, τ q' ∈ T :=
    mem_of_superset self_mem_nhdsWithin (fun _ hz ↦ hτT hz)
  exact Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp hS hT hK hKS
    (image_subset_iff.mpr (fun x hx ↦ hτT (hKS hx))) hτ hf₀ hL hwithin
    (Eventually.of_forall fun _ ↦ hL) (Eventually.of_forall fun _ ↦ hwithin)
    (Eventually.of_forall fun _ q hq ↦ hτ q (hKS hq)) hf
    (fun _ ↦ tendstoUniformlyOn_const_self _ _ _) hjet r

end FixedPullback

section LinearReadout

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Apply a smoothly varying fixed family of linear maps to convergent within jets. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fixed_clm_apply
    {S K : Set E} {A : E → F →L[ℝ] G} {f : ℕ → E → F} {f₀ : E → F}
    (hS : UniqueDiffOn ℝ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hA : ContDiffOn ℝ ∞ A S) (hf₀ : ContDiffOn ℝ ∞ f₀ S)
    (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) S)
    (hjet : ∀ j : ℕ, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ j (f i) S)
      (iteratedFDerivWithin ℝ j f₀ S) atTop K) (r : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ r (fun x ↦ A x (f i x)) S)
      (iteratedFDerivWithin ℝ r (fun x ↦ A x (f₀ x)) S) atTop K := by
  let d : ℕ → E → F := fun i ↦ f i - f₀
  have hd : ∀ᶠ i in atTop, ContDiffOn ℝ (r : ℕ) (d i) S :=
    hf.mono fun i hi ↦ ((hi.sub hf₀).of_le (by simp))
  have hdjet (j : ℕ) (_ : j ≤ r) :
      TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ j (d i) S) (fun _ ↦ 0) atTop K := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 (hjet j) ε hε] with i hi hq x hx
    rw [dist_zero_left, show d i = f i - f₀ by rfl,
      iteratedFDerivWithin_sub_apply ((hi x (hKS hx)).of_le (by simp))
        ((hf₀ x (hKS hx)).of_le (by simp)) hS (hKS hx), ← dist_eq_norm]
    exact (dist_comm _ _).trans_lt (hq x hx)
  have hc := ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp
    (n := r) (τ := id) (hA.of_le (by simp)) contDiff_id.contDiffOn hS hS
    (fun _ hx ↦ hx) hK hKS hd (by simpa only [id_eq] using hdjet)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hc ε hε] with i hi hq x hx
  have he : (fun y ↦ A y (d i (id y))) =
      (fun y ↦ A y (f i y)) - (fun y ↦ A y (f₀ y)) := by
    funext y
    exact map_sub (A y) (f i y) (f₀ y)
  specialize hq x hx
  rw [dist_zero_left, he,
    iteratedFDerivWithin_sub_apply ((hA.clm_apply hi x (hKS hx)).of_le (by simp))
      ((hA.clm_apply hf₀ x (hKS hx)).of_le (by simp)) hS (hKS hx), ← dist_eq_norm,
    dist_comm] at hq
  exact hq

end LinearReadout

end JainFirst.Unconditional.Extraction.SmallEnergy
