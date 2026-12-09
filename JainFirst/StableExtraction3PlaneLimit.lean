module

public import JainFirst.StableExtraction3Source
public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
public import JainFirst.StableExtraction2Rescaling

/-!
# C¹ and smooth compactness for bounded-gradient plane curves

The fixed-source plane case needs only spatial C¹ convergence of the structures.
Embedded value and derivative limits are extracted, the limiting equation is
proved in manifold charts, and the qualitative interior bootstrap makes the
limit smooth. A positive normalized derivative prevents collapse to a constant.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Plane curves with compact first-derivative bounds and varying spatially C¹
structures have a smooth limiting solution along a common embedded C¹ subsequence.
All compact-subset integrals of any smooth two-form converge along that subsequence. -/
theorem exists_smooth_plane_limit_of_compact_derivative_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (form : SmoothTwoForm Iₘ M)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {u : ℕ → ℂ → M} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) Iₘ 3 (u n))
    (hcr : ∀ n z, mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z I =
      J n (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)))
    (hbd : ∀ K, IsCompact K → ∃ C, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v ∧
      (∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z I = J₀ (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ))) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ u (σ n))) (fderiv ℝ (e ∘ v)) atTop ∧
      ∀ K, IsCompact K →
        Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u (σ n)) univ z)
          atTop (𝓝 (∫ z in K, boundaryAreaDensity form v univ z)) := by
  have hjet : ∀ {φ : ℕ → ℕ} {w : ℂ → W}, StrictMono φ → ContinuousOn w univ →
      MapsTo w univ (range e) →
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) w atTop univ →
      EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) univ) univ := by
    intro φ w hφ hw hwM hlim x hx
    have h := JainFirst.equicontinuousWithinAt_embedded_fderivWithin_of_interior_source
      he he' uniqueDiffOn_univ (Z := ∅) (x := x) (J := fun n ↦ J (φ n)) (J₀ := J₀)
      (fun n ↦ (hu (φ n)).contMDiffOn)
      (fun n z _ ↦ by simpa only [mfderivWithin_univ] using hcr (φ n) z)
      (fun p y hy ↦ tendstoContDiffAt_iff.2 fun k hk ↦
        ((hconv p y hy).tendsto_iteratedFDeriv hk).comp
          (hφ.tendsto_atTop.prodMap tendsto_id))
      (by simpa using hw) (by simpa using hwM) (by simpa using hlim)
      (fun K hK _ ↦ (hbd K hK).imp fun C hC n z hz ↦ by
        simpa only [fderivWithin_univ] using hC (φ n) z hz) (by simp)
    simpa only [Finset.coe_empty, sdiff_empty] using h
  obtain ⟨σ, v, hσ, hv, hval, hder, hvcr⟩ :=
    exists_C1_subseq_of_closedSource_derivative_equicontinuity he he' isClosed_univ
      convex_univ uniqueDiffOn_univ
      (fun p y hy ↦ (hconv p y hy).of_le (by decide : 0 ≤ 1))
      (fun n ↦ (hu n).contMDiffOn)
      (fun n z _ ↦ by simpa only [mfderivWithin_univ] using hcr n z)
      (fun K hK _ ↦ (hbd K hK).imp fun C hC n z hz ↦ by
        simpa only [fderivWithin_univ] using hC n z hz) hjet
  have hvcr' : ∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z I =
      J₀ (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ)) := by
    simpa only [mfderivWithin_univ, mem_univ, forall_const] using hvcr
  have hvsm := Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation
    (I := Iₘ) (v := v) J₀ isOpen_univ hv (fun z _ ↦ hvcr' z)
  refine ⟨σ, v, hσ, contMDiffOn_univ.1 hvsm, hvcr', ?_, ?_, ?_⟩
  · exact tendstoLocallyUniformlyOn_univ.1 hval
  · simpa only [fderivWithin_univ, tendstoLocallyUniformlyOn_univ] using hder
  · exact fun K hK ↦ tendsto_setIntegral_areaDensity_of_embedded_C1 form he he'
      uniqueDiffOn_univ uniqueDiffOn_univ Subset.rfl
      (fun n ↦ ((hu (σ n)).of_le (by norm_num)).contMDiffOn) hv hval hder hK (subset_univ K)

end JainFirst.StableExtraction
