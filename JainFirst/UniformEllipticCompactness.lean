module

public import JainFirst.UniformEllipticDisc

/-!
# Varying-disc compactness without a boundary equicontinuity premise

The geometric boundary derivative theorem discharges the remaining equicontinuity input
of the integrated C¹ compactness theorem. The concentration threshold remains uniform
in the sequence.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "𝔻" => closedBall (0 : ℂ) 1

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- C¹ compactness off finitely many concentration points for discs with varying tame
structures and boundary on a compact embedded Lagrangian. No boundary equicontinuity
hypothesis is required. The same positive threshold applies to every sequence of discs. -/
theorem exists_C1_subseq_off_finset_of_varying_discs
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p))
    {hω : form.IsNondegenerate} {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ (x : M) z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℂ → M⦄ ⦃Emax : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u n) (𝔻)) →
      (∀ n : ℕ, ∀ z ∈ 𝔻,
        mfderivWithin 𝓘(ℝ, ℂ) I (u n) (𝔻) z Complex.I =
          J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) (𝔻) z (1 : ℂ))) →
      (∀ n, MapsTo (u n) (sphere 0 1) (range i)) →
      (∀ n, ∫ z in 𝔻, boundaryAreaDensity form (u n) (𝔻) z ≤ Emax) →
      ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
        StrictMono φ ∧ ↑Z ⊆ 𝔻 ∧ Z.card * δ ≤ Emax ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z r ∩ 𝔻,
            boundaryAreaDensity form (u (φ n)) (𝔻) y) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (𝔻 \ ↑Z) ∧
        MapsTo v (sphere 0 1 \ ↑Z) (range i) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (𝔻 \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) (𝔻))
          (fderivWithin ℝ (e ∘ v) (𝔻 \ ↑Z)) atTop (𝔻 \ ↑Z) ∧
        ∀ z ∈ 𝔻 \ (Z : Set ℂ),
          mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z Complex.I =
            J OnePoint.infty (v z)
              (mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z (1 : ℂ)) := by
  obtain ⟨δ, hδ, hcompact⟩ :=
    exists_C1_subseq_off_finset_of_varying_discs_of_boundary_derivative_equicontinuity
      he he' hJ hL hconv
  have hcoe : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      using (OnePoint.tendsto_coe_infty (X := ℕ))
  refine ⟨δ, hδ, ?_⟩
  intro u Emax hu hcr huL hE
  apply hcompact hu hcr huL hE
  intro φ Z w hφ hw _ hlim hbd z hz
  apply HigherConvergence.equicontinuousWithinAt_embedded_fderivWithin_of_boundary_disc
    he he' hL (hJ OnePoint.infty) (fun n ↦ hu (φ n)) (fun n ↦ hcr (φ n))
    (fun n ↦ huL (φ n)) ?_ hw hlim hbd hz
  intro p y hy
  exact tendstoContDiffAt_iff.2 fun k hk ↦
    ((hconv p y hy).tendsto_iteratedFDeriv hk).comp
      ((hcoe.comp hφ.tendsto_atTop).prodMap tendsto_id)

end JainFirst
