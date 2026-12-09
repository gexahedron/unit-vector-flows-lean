module

public import JainFirst.StableExtraction3PlaneArea
public import JainFirst.StableExtraction3BoundaryComponent
public import JainFirst.StableExtraction3BoundedDisc
public import JainFirst.StableExtraction2Minimal
import TauCeti.Topology.Sequences
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# A nonconstant reparametrized C¹ component for a closed form

Bounded gradients give a component directly. Otherwise compact blow-up extraction,
closed-source Hofer normalization and the finite/infinite normalized-distance
dichotomy apply. The strict sphere gap excludes the infinite branch; the finite
branch gives a full-area disc and genuine automorphisms. Closedness is explicit.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- For a closed ambient form, the minimal disc area and strict sphere gap give
a nonconstant full-area disc component and embedded local C¹ convergence after
disc automorphisms. No extraction, gradient bound or jet premise is supplied. -/
theorem exists_disc_C1_component_of_isClosed
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : Floer.StructuresConverge J J₀) {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant → A ≤ d.val.area form)
    (hsphere : ∀ s : Floer.HolomorphicSphere J₀,
      (∃ x y, s.val x ≠ s.val y) → A < s.area form)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n))
    (hu : ∀ n, (u n).val.area form = A) :
    ∃ (σ : ℕ → ℕ) (ρ : ℕ → Floer.DiscAutomorphism)
      (d : Floer.HolomorphicDisc Iₘ (range j) J₀) (Z : Finset ℂ),
      StrictMono σ ∧ d.val.Nonconstant ∧ d.val.area form = A ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val ∘ (ρ n).toFun)
        (e ∘ d.val) atTop (Floer.closedDisc \ (↑Z : Set ℂ)) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘ (ρ n).toFun) Floer.closedDisc)
        (fderivWithin ℝ (e ∘ d.val) (Floer.closedDisc \ (↑Z : Set ℂ))) atTop
          (Floer.closedDisc \ (↑Z : Set ℂ)) := by
  classical
  have huniq : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  have hf (n : ℕ) : ContDiffOn ℝ 1 (e ∘ (u n).val) Floer.closedDisc :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((u n).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)))
  by_cases hB : ∃ B, ∀ n, ∀ z ∈ Floer.closedDisc,
      ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc z‖ ≤ B
  · obtain ⟨σ, d, hσ, hnc, harea, hval, hder⟩ :=
      exists_nonconstant_disc_limit_of_bounded_derivatives he he' hL hJ₀ hconv u hA hu hB
    refine ⟨σ, fun _ ↦ Floer.DiscAutomorphism.refl, d, ∅, hσ, hnc, harea, ?_, ?_⟩
    · simpa [Floer.DiscAutomorphism.refl] using hval
    · simpa [Floer.DiscAutomorphism.refl] using hder
  have hunb : ∀ B : ℝ, ∃ n, ∃ z ∈ Floer.closedDisc,
      B < ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc z‖ := by
    simpa only [not_exists, not_forall, not_le, exists_prop] using hB
  obtain ⟨τ, hτ, z, hz, z₀, hz₀, hlim, hblow⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_strictMono_tendsto_atTop
      (fun n ↦ (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        ((hf n).continuousOn_fderivWithin huniq le_rfl).norm) hunb
  obtain ⟨c, ε, R, hc, hε, _, hε₀, hR, _, hscale⟩ :=
    exists_normalized_scales_of_disc_derivative_blowup (fun n ↦ hf (τ n))
      hz hz₀ hlim hblow
  obtain ⟨ψ, hψ, hfinite | hinfinite⟩ := exists_disc_rescaling_dichotomy hc hε
  · obtain ⟨b, hb, hgap⟩ := hfinite
    have ha : StrictMono (τ ∘ ψ) := hτ.comp hψ
    have hcoeff (p : M) (y : E) (hy : y ∈ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ 3 (fun n ↦ (J (τ (ψ n))).inChart p) (J₀.inChart p) atTop y := by
      refine tendstoContDiffAt_iff.2 fun k hk ↦ ?_
      exact ((hconv.tendstoContDiffAt_atTop 3 p hy).tendsto_iteratedFDeriv hk).comp
        (ha.tendsto_atTop.prodMap tendsto_id)
    obtain ⟨σ, ρ, d, hσ, hnc, harea, hval, hder⟩ :=
      exists_disc_C1_component_of_normalized_boundary_rescaling he he' hclosed hL
        (fun n ↦ hJ (τ (ψ n))) hJ₀ hcoeff (fun n ↦ u (τ (ψ n)))
        (fun n ↦ (hu (τ (ψ n))).le) hdisc (fun n ↦ hc (ψ n)) (fun n ↦ hε (ψ n))
        (hε₀.comp hψ.tendsto_atTop) (hR.comp hψ.tendsto_atTop) hb hgap
        (hψ.tendsto_atTop.eventually hscale)
    refine ⟨τ ∘ ψ ∘ σ, ρ, d, {1}, hτ.comp (hψ.comp hσ), hnc, harea, ?_, ?_⟩
    · simpa only [Function.comp_apply, Finset.coe_singleton] using hval
    · simpa only [Function.comp_apply, Finset.coe_singleton] using hder
  · have ha : StrictMono (τ ∘ ψ) := hτ.comp hψ
    apply False.elim
    apply not_infinite_distance_normalized_disc_rescaling_of_sphere_gap
      ⟨hclosed, hω⟩ he he' (fun n ↦ hJ (τ (ψ n))) hJ₀ ?_
      (fun n ↦ u (τ (ψ n))) (fun n ↦ (hu (τ (ψ n))).le) hsphere
      (fun n ↦ hε (ψ n)) (hR.comp hψ.tendsto_atTop) hinfinite
      (hψ.tendsto_atTop.eventually hscale)
    intro p y hy
    refine tendstoContDiffAt_iff.2 fun k hk ↦ ?_
    exact ((hconv.tendstoContDiffAt_atTop 1 p hy).tendsto_iteratedFDeriv hk).comp
      (ha.tendsto_atTop.prodMap tendsto_id)

/-- For a closed form, the minimal positive disc area and strict sphere gap
give the complete stable-extraction output. Its nonconstant C¹ component is
constructed, and the full-area theorem proves the exact area and node conclusions. -/
theorem stable_extraction_of_isClosed
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : Floer.StructuresConverge J J₀) {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant → A ≤ d.val.area form)
    (hsphere : ∀ s : Floer.HolomorphicSphere J₀,
      (∃ x y, s.val x ≠ s.val y) → A < s.area form)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n))
    (hu : ∀ n, (u n).val.area form = A) :
    ∃ (n k : ℕ) (τ : ℕ → ℕ) (d : Fin n → Floer.HolomorphicDisc Iₘ (range j) J₀)
      (s : Fin k → Floer.HolomorphicSphere J₀) (f : Fin n → ℕ → Floer.DiscAutomorphism)
      (P : Fin n → Finset ℂ),
      StrictMono τ ∧ (∀ i, ↑(P i) ⊆ Floer.closedDisc) ∧
      ((∑ i, (d i).val.area form) + ∑ l, (s l).area form = A) ∧
      (∀ i, TendstoLocallyUniformlyOn (fun m ↦ (u (τ m)).val ∘ (f i m).toFun)
        (d i).val atTop (Floer.closedDisc \ ↑(P i))) ∧
      (∀ i, (d i).val.area form = A → ∀ z ∈ P i, ∀ ε > 0, ∃ r > 0, ∀ᶠ m in atTop,
        ∀ x ∈ Floer.closedDisc ∩ ball z r, ∀ y ∈ Floer.closedDisc ∩ ball z r,
          dist ((u (τ m)).val ((f i m).toFun x))
            ((u (τ m)).val ((f i m).toFun y)) < ε) := by
  obtain ⟨σ, ρ, d, Z, hσ, hnc, _, hval, hder⟩ :=
    exists_disc_C1_component_of_isClosed he he' hclosed hL hJ hJ₀ hconv hA hdisc hsphere u hu
  exact stable_extraction_of_embedded_C1_limit he he' hL hJ hJ₀ hconv hdisc u hu
    hσ ρ d Z hnc hval hder

end JainFirst.StableExtraction
