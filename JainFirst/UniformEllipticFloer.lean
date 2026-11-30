module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
public import JainFirst.UniformEllipticCompactness
import JainFirst.Floer.Cards.UniformDiscEnergyGap

/-!
# The varying-disc interface with the jet premise discharged

The geometric boundary equicontinuity estimate applies to every subsequence in the
Floer interface. Thus its explicit `hjet` premise follows from `StructuresConverge`
and the original geometric data. The limit is smooth in the interior; uniform
higher-order boundary estimates are still needed for the `hsmooth` interface.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {F H' N W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}

/-- The original varying-disc subsequence conclusion, with the explicit boundary
jet-equicontinuity premise discharged by the converging adapted-coordinate construction. -/
theorem exists_disc_subseq_with_smooth_interior
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ m, form.Tames (J m)) (hJ₀ : form.Tames J₀) (hconv : StructuresConverge J J₀)
    {u : (m : ℕ) → HolomorphicDisc I (range j) (J m)} {A : ℝ}
    (hE : ∀ m, (u m).val.area form ≤ A) :
    ∃ (δ : ℝ) (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
      0 < δ ∧ StrictMono σ ∧ ↑Z ⊆ closedDisc ∧ Z.card * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ m in atTop,
        δ ≤ ∫ w in ball z r ∩ closedDisc, boundaryAreaDensity form (u (σ m)).val closedDisc w) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (closedDisc \ ↑Z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (openDisc \ ↑Z) ∧ MapsTo v (discBoundary \ ↑Z) (range j) ∧
      TendstoLocallyUniformlyOn (fun m ↦ e ∘ (u (σ m)).val) (e ∘ v) atTop (closedDisc \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun m ↦ fderivWithin ℝ (e ∘ (u (σ m)).val) closedDisc)
        (fderivWithin ℝ (e ∘ v) (closedDisc \ ↑Z)) atTop (closedDisc \ ↑Z) ∧
      ∀ z ∈ closedDisc \ (↑Z : Set ℂ), mfderivWithin 𝓘(ℝ, ℂ) I v (closedDisc \ ↑Z) z Complex.I =
        J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v (closedDisc \ ↑Z) z (1 : ℂ)) := by
  have hJT (p : OnePoint ℕ) : form.Tames (structureFamily J J₀ p) := by
    cases p with
    | infty => simpa only [structureFamily_infty] using hJ₀
    | coe m => simpa only [structureFamily_coe] using hJ m
  obtain ⟨δ, hδ, hcompact⟩ :=
    exists_C1_subseq_off_finset_of_varying_discs
      he he' hJT hL (fun x _ hz ↦ by
        simpa only [structureFamily_infty] using hconv.tendstoContDiffAt 3 x hz)
  simp only [structureFamily_coe, structureFamily_infty] at hcompact
  obtain ⟨σ, Z, v, hσ, hZ, hcard, hcost, hv₁, hvL, hcv, hcv', hcr⟩ :=
    hcompact (u := fun m ↦ (u m).val) (Emax := A)
      (fun m ↦ (u m).val.smooth.of_le (by norm_num)) (fun m ↦ (u m).cr_on_closedDisc)
      (fun m ↦ (u m).val.boundary) hE
  refine ⟨δ, σ, Z, v, hδ, hσ, hZ, hcard, hcost, hv₁, ?_, hvL, hcv, hcv', hcr⟩
  let S := openDisc \ (↑Z : Set ℂ)
  have hS : IsOpen S := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have hsub : S ⊆ closedDisc \ (↑Z : Set ℂ) := sdiff_subset_sdiff_left ball_subset_closedBall
  refine contMDiffOn_of_contMDiffOn_one_of_discEquation J₀ hS (hv₁.mono hsub) (fun z hz ↦ ?_)
  have h := hcr z (hsub hz)
  rwa [mfderivWithin_of_mem_nhds (mem_of_superset (hS.mem_nhds hz) hsub)] at h

end JainFirst.Floer
