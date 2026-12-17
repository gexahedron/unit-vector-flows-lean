module

public import JainFirst.StableExtraction2Convergence
public import JainFirst.UniformEllipticCompactness
public import JainFirst.Floer.Cards.UniformDiscEnergyGap
public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
import Mathlib.Analysis.Complex.Convex

/-!
# Finite-set extraction with boundary derivative transport discharged

The geometric moving-chart theorem supplies the global boundary derivative
hypothesis in the SX2 extraction interface. The resulting subsequence has local
embedded C¹ convergence, its limiting equation, and convergence of all compact
area integrals. No boundary equicontinuity premise remains.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

omit [CompactSpace M] in
/-- Compact chart-jet convergence of structures gives spatial convergence of
any fixed finite order along the original natural-number index. -/
theorem _root_.JainFirst.Floer.StructuresConverge.tendstoContDiffAt_atTop
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (h : Floer.StructuresConverge J J₀) (k : ℕ) (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    TendstoContDiffAt ℝ k (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y := by
  have hcoe : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      using (OnePoint.tendsto_coe_infty (X := ℕ))
  refine tendstoContDiffAt_iff.2 fun j hj ↦ ?_
  simpa [Function.comp_def] using
    ((h.tendstoContDiffAt k p hy).tendsto_iteratedFDeriv hj).comp
      (hcoe.prodMap tendsto_id)

/-- Varying tame discs of bounded area have a finite-set C¹ limit with local area
convergence. Boundary derivative equicontinuity is derived from the geometric
moving adapted-chart theorem. -/
theorem exists_disc_subseq_with_local_area_convergence
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀)
    {u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n)} {A : ℝ}
    (hE : ∀ n, (u n).val.area form ≤ A) :
    ∃ (δ : ℝ) (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
      0 < δ ∧ StrictMono σ ∧ ↑Z ⊆ Floer.closedDisc ∧ Z.card * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ w in ball z r ∩ Floer.closedDisc,
          boundaryAreaDensity form (u (σ n)).val Floer.closedDisc w) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (Floer.closedDisc \ ↑Z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (Floer.openDisc \ ↑Z) ∧
      MapsTo v (Floer.discBoundary \ ↑Z) (range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val) (e ∘ v) atTop
        (Floer.closedDisc \ ↑Z) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val) Floer.closedDisc)
        (fderivWithin ℝ (e ∘ v) (Floer.closedDisc \ ↑Z)) atTop (Floer.closedDisc \ ↑Z) ∧
      (∀ z ∈ Floer.closedDisc \ (↑Z : Set ℂ),
        mfderivWithin 𝓘(ℝ, ℂ) I v (Floer.closedDisc \ ↑Z) z Complex.I =
          J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v (Floer.closedDisc \ ↑Z) z (1 : ℂ))) ∧
      ∀ K, IsCompact K → K ⊆ Floer.closedDisc \ (↑Z : Set ℂ) →
        Tendsto (fun n ↦ ∫ z in K,
          boundaryAreaDensity form (u (σ n)).val Floer.closedDisc z) atTop
          (𝓝 (∫ z in K, boundaryAreaDensity form v (Floer.closedDisc \ ↑Z) z)) := by
  apply exists_disc_subseq_with_local_area_convergence_of_boundary_equicontinuity
    he he' hL hJ hJ₀ hJlim hE
  intro σ Z w hσ hw _ hlim hbd z hz
  apply HigherConvergence.equicontinuousWithinAt_embedded_fderivWithin_of_boundary_disc
    he he' hL hJ₀ (fun n ↦ (u (σ n)).val.smooth.of_le (by norm_num))
    (fun n ↦ (u (σ n)).cr_on_closedDisc) (fun n ↦ (u (σ n)).val.boundary)
    ?_ hw hlim hbd hz
  intro p y hy
  refine tendstoContDiffAt_iff.2 fun k hk ↦ ?_
  simpa [Function.comp_def] using
    ((hJlim.tendstoContDiffAt_atTop 3 p hy).tendsto_iteratedFDeriv hk).comp
    (hσ.tendsto_atTop.prodMap tendsto_id)

end JainFirst.StableExtraction
