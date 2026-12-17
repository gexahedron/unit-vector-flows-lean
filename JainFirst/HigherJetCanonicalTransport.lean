module

public import JainFirst.HigherJetLocalData
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Canonical-chart transport of uniform higher jets

The within-domain chain estimate transports every finite jet without changing the
source window. Applied to smoothly converging inverse target charts, this converts
adapted-coordinate bounds to the canonical chart bounds used by disc compactness.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

private theorem bound_finite_orders {α : Type*} {a : ℕ → α → ℝ}
    (h : ∀ i, ∃ B, ∀ x, a i x ≤ B) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ k, ∀ x, a i x ≤ B := by
  classical
  choose b hb using h
  let B := 1 + ∑ i ∈ Finset.range (k + 1), max (b i) 0
  have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), max (b i) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨B, by dsimp [B]; linarith, fun i hi x => ?_⟩
  have hbi : max (b i) 0 ≤ ∑ j ∈ Finset.range (k + 1), max (b j) 0 :=
    Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_range.2 (by omega))
  exact (hb i x).trans ((le_max_left _ _).trans (hbi.trans (by dsimp [B]; linarith)))

/-- Composition preserves uniform bounds for every within jet on a fixed evaluation
set. The outer jets are only bounded at the actual images of this set. -/
theorem exists_uniform_within_jet_bounds_comp
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {S K : Set A} {T : Set B} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hKS : K ⊆ S) {f : ℕ → A → B} {g : ℕ → B → C}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) S) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) T)
    (hm : ∀ n, MapsTo (f n) S T)
    (hinner : ∀ k : ℕ, ∃ B, ∀ n, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ k (f n) S x‖ ≤ B)
    (houter : ∀ k : ℕ, ∃ B, ∀ n, ∀ i ≤ k, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ i (g n) T (f n x)‖ ≤ B) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ k (g n ∘ f n) S x‖ ≤ B := by
  intro k
  obtain ⟨D, hD, hb⟩ := bound_finite_orders
    (a := fun i (p : ℕ × K) => ‖iteratedFDerivWithin ℝ i (f p.1) S p.2‖)
    (fun i => by
      obtain ⟨B, hB⟩ := hinner i
      exact ⟨B, fun p => hB p.1 p.2 p.2.property⟩) k
  obtain ⟨C, hC⟩ := houter k
  refine ⟨k.factorial * C * D ^ k, fun n x hx => ?_⟩
  apply norm_iteratedFDerivWithin_comp_le (hg n) (hf n) (by simp) hT hS (hm n)
    (hKS hx) (fun i hi => hC n i hi x hx)
  intro i hi hik
  exact (hb i hik (n, ⟨x, hx⟩)).trans (le_self_pow₀ hD (by omega))

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [I.Boundaryless] in
/-- Uniform adapted-coordinate jets transport to canonical-chart jets on the same
source window. The inverse charts converge in all orders on one common target window;
the solutions have images in a fixed compact subset of that window. -/
theorem exists_uniform_canonical_jets_of_adapted_jets
    (x : M) (ψ : ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (ψ₀ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {T C : Set V} (hT : IsOpen T) (hC : IsCompact C) (hCT : C ⊆ T)
    (hTψ : ∀ n, T ⊆ (ψ n).target) (hTψ₀ : T ⊆ ψ₀.target)
    (hTχ : ∀ n, MapsTo (ψ n).symm T (extChartAt I x).source)
    (hTχ₀ : MapsTo ψ₀.symm T (extChartAt I x).source)
    (hconv : ∀ k : ℕ, ∀ y ∈ T,
      TendstoContDiffAt ℝ k (fun n => extChartAt I x ∘ (ψ n).symm)
        (extChartAt I x ∘ ψ₀.symm) atTop y)
    {S K : Set ℂ} (hS : UniqueDiffOn ℝ S) (hKS : K ⊆ S) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) S)
    (hmu : ∀ n, MapsTo (u n) S (ψ n).source)
    (himage : ∀ n, MapsTo (ψ n ∘ u n) S C)
    (hjets : ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (ψ n ∘ u n) S z‖ ≤ B) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (extChartAt I x ∘ u n) S z‖ ≤ B := by
  let χ := extChartAt I x
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x))
  let a (n : ℕ) := χ ∘ (ψ n).symm
  let a₀ := χ ∘ ψ₀.symm
  have ha (n : ℕ) : ContDiffOn ℝ ∞ (a n) T := contMDiffOn_iff_contDiffOn.1
    (hχ.comp ((ψ n).symm.contMDiffOn.mono (hTψ n)) (hTχ n))
  have ha₀ : ContDiffOn ℝ ∞ a₀ T := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (ψ₀.symm.contMDiffOn.mono hTψ₀) hTχ₀)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (ψ n ∘ u n) S :=
    contMDiffOn_iff_contDiffOn.1 ((ψ n).contMDiffOn.comp (hu n) (hmu n))
  have hb := exists_uniform_within_jet_bounds_comp hS hT.uniqueDiffOn hKS hf ha
    (fun n => (himage n).mono_right hCT) hjets (fun k => ?_)
  · intro k
    obtain ⟨B, hB⟩ := hb k
    refine ⟨B, fun n z hz => ?_⟩
    have heq : EqOn (a n ∘ (ψ n ∘ u n)) (χ ∘ u n) S := fun y hy =>
      congrArg χ ((ψ n).left_inv (hmu n hy))
    rw [← iteratedFDerivWithin_congr heq (hKS hz)]
    exact hB n z hz
  · obtain ⟨B, -, hB⟩ := exists_uniform_jet_bound_of_convergence hT hC hCT ha ha₀ hconv k
    exact ⟨B, fun n i hi z hz => by
      rw [iteratedFDerivWithin_of_isOpen i hT (hCT (himage n (hKS hz)))]
      exact hB n i hi _ (himage n (hKS hz))⟩

end JainFirst.HigherConvergence
