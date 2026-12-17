module

public import JainFirst.StableExtraction3ClosedExtraction
public import JainFirst.StableExtraction3Gradient

/-!
# The remaining higher-jet premise for minimal-disc compactness

For a closed form, nonconstant C¹ extraction is proved. The frozen compactness
conclusion therefore reduces to the explicit canonical-chart higher-jet bounds.
The initial embedded gradient bound is proved separately for the reparametrized
sequence directly; it is not assumed through the higher-jet premise.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}

/-- Uniformly converging reparametrized discs have uniformly bounded full embedded
first derivatives. The source automorphisms are incorporated into the curves. -/
theorem exists_bound_first_derivatives_of_reparametrized_disc_convergence
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hconv : StructuresConverge J J₀)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
    (v : HolomorphicDisc I (range j) J₀) (ρ : ℕ → DiscAutomorphism)
    (hval : TendstoUniformlyOn (fun n ↦ (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc) :
    ∃ B, ∀ n, ∀ z ∈ closedDisc,
      ‖fderivWithin ℝ (e ∘ (u n).val ∘ (ρ n).toFun) closedDisc z‖ ≤ B := by
  simpa only [HolomorphicDisc.reparametrize, Disc.precompose, Function.comp_assoc] using
    exists_bound_embedded_disc_derivatives_of_uniform_convergence he he' hL hJ₀ hconv
      (fun n ↦ (u n).reparametrize (ρ n)) v.val.smooth.continuousOn hval

/-- For a closed form, the frozen minimal-disc compactness conclusion follows
from the remaining explicit all-order canonical-chart jet bounds. Nonconstant
C¹ extraction is proved here; the higher-jet premise remains open. -/
theorem MinimalDiscCompactness_of_isClosed_and_local_jet_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j)
    (hjets : ∀ (J : ℕ → SmoothAlmostComplexStructure I M)
      (J₀ : SmoothAlmostComplexStructure I M),
      (∀ n, form.Compatible (J n)) → form.Compatible J₀ → StructuresConverge J J₀ →
      ∀ (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
        (v : HolomorphicDisc I (range j) J₀) (ρ : ℕ → DiscAutomorphism),
        TendstoUniformlyOn (fun n ↦ (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc →
        ∀ (x : M) z, z ∈ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source →
          ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
            ‖iteratedFDerivWithin ℝ k
              (extChartAt I x ∘ (u n).val ∘ (ρ n).toFun) closedDisc y‖ ≤ B) :
    MinimalDiscCompactness hL := by
  apply MinimalDiscCompactness_of_C1_extraction_and_local_jet_bounds he he' hL ?_ hjets
  intro J J₀ A hJ hJ₀ hconv hA hdisc hsphere u hu
  obtain ⟨σ, ρ, d, Z, hσ, hnc, _, hval, hder⟩ :=
    exists_disc_C1_component_of_isClosed he he' hclosed hL
      (fun n ↦ (hJ n).tames) hJ₀.tames hconv hA hdisc hsphere u hu
  exact ⟨σ, ρ, d, Z, hσ, hnc, hval, hder⟩

end JainFirst.Floer
