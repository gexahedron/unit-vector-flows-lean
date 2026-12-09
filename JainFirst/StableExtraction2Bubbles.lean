module

public import JainFirst.StableExtraction2Area
public import JainFirst.StableExtraction2Accounting
public import JainFirst.StableExtraction2Disc
public import JainFirst.StableExtractionSphere
public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Area bounds and compactification of rescaled limits

Compact-region area convergence and an area budget imply finite total area of a
smooth rescaled limit. The complete half-plane compactifies to a disc, whereas the
complete plane compactifies to a sphere. At the minimal disc area the disc has full
area and the strict sphere gap excludes a nonconstant plane.

The existence and convergence of the rescaled maps are not assumed through a
structure or a compactness certificate. Local integral limits and their bounds are
explicit premises, discharged by C¹ convergence and change of variables when such
a rescaling has been extracted.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem nonneg_areaDensity_of_equation (hJ : form.Tames J)
    {u : ℂ → M} {D : Set ℂ} {z : ℂ}
    (hcr : mfderivWithin 𝓘(ℝ, ℂ) I u D z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u D z (1 : ℂ))) :
    0 ≤ boundaryAreaDensity form u D z := by
  rw [boundaryAreaDensity, hcr]
  by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I u D z (1 : ℂ) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le

/-- A smooth plane with local area limits bounded by the original sequence area
compactifies to a sphere of area at most that budget. Finite total area is a conclusion. -/
theorem exists_sphere_of_plane_local_area_limits
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {e : ℕ → ℂ → ℝ} {A : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hcr : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hlim : ∀ K, IsCompact K →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop
        (𝓝 (∫ z in K, boundaryAreaDensity form u univ z)))
    (hbound : ∀ K, IsCompact K → ∀ᶠ n in atTop, (∫ z in K, e n z) ≤ A) :
    ∃ s : Floer.HolomorphicSphere J,
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = u z) ∧
      s.area form = ∫ z : ℂ, boundaryAreaDensity form u univ z ∧ s.area form ≤ A := by
  have hnn (z : ℂ) (_ : z ∈ (univ : Set ℂ)) :
      0 ≤ boundaryAreaDensity form u univ z :=
    nonneg_areaDensity_of_equation hJ (by simpa only [mfderivWithin_univ] using hcr z)
  have huSmooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ u := contMDiffOn_univ.1
    (Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J isOpen_univ hu.contMDiffOn
      (fun z _ ↦ hcr z))
  obtain ⟨hi, hle⟩ := integrableOn_and_integral_le_of_local_area_limits isClosed_univ
    (continuousOn_boundaryAreaDensity form uniqueDiffOn_univ hu.contMDiffOn)
    hnn (fun K hK _ ↦ hlim K hK) (fun K hK _ ↦ hbound K hK)
  obtain ⟨s, hs, harea, -⟩ := exists_holomorphicSphere_of_finite_area_plane hω hJ
    (huSmooth.of_le (by norm_num)) hcr
    (integrableOn_univ.1 hi)
  refine ⟨s, hs, harea, harea.le.trans ?_⟩
  simpa only [setIntegral_univ] using hle

/-- The strict sphere gap excludes every nonconstant smooth plane whose local
area limits fit in the original disc budget. No finite-area hypothesis is supplied. -/
theorem plane_constant_of_local_area_limits_of_sphere_gap
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {e : ℕ → ℂ → ℝ} {A : ℝ}
    (hsphere : ∀ s : Floer.HolomorphicSphere J,
      (∃ x y, s.val x ≠ s.val y) → A < s.area form)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hcr : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hlim : ∀ K, IsCompact K →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop
        (𝓝 (∫ z in K, boundaryAreaDensity form u univ z)))
    (hbound : ∀ K, IsCompact K → ∀ᶠ n in atTop, (∫ z in K, e n z) ≤ A) :
    ∀ x y, u x = u y := by
  obtain ⟨s, hs, -, hle⟩ := exists_sphere_of_plane_local_area_limits hω hJ hu hcr hlim hbound
  intro x y
  by_contra hxy
  have hnc : ∃ a b, s.val a ≠ s.val b := by
    refine ⟨(x : OnePoint ℂ), (y : OnePoint ℂ), ?_⟩
    simpa only [hs] using hxy
  exact (hsphere s hnc).not_ge hle

variable {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {j : N → M}

/-- A nonconstant smooth half-plane with compact-region area limits bounded by the
original disc area gives a nonconstant disc bubble of at most that area. -/
theorem exists_disc_of_halfPlane_local_area_limits
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' j)
    {u : ℂ → M} {e : ℕ → ℂ → ℝ} {A : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u boundaryHalfPlane)
    (hcr : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (hub : ∀ z : ℂ, z.im = 0 → u z ∈ range j)
    (hnc : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, u x ≠ u y)
    (hlim : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop
        (𝓝 (∫ z in K, boundaryAreaDensity form u boundaryHalfPlane z)))
    (hbound : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
      ∀ᶠ n in atTop, (∫ z in K, e n z) ≤ A) :
    ∃ d : Floer.HolomorphicDisc I (range j) J, d.val.Nonconstant ∧
      d.val.area form ≤ A ∧
      d.val.area form = ∫ z in boundaryHalfPlane,
        boundaryAreaDensity form u boundaryHalfPlane z := by
  have hD : IsClosed boundaryHalfPlane := isClosed_le continuous_const continuous_im
  obtain ⟨hi, hle⟩ := integrableOn_and_integral_le_of_local_area_limits hD
    (continuousOn_boundaryAreaDensity form (uniqueDiffOn_setOfPred_le_im 0)
      (hu.of_le (by simp)))
    (fun z hz ↦ nonneg_areaDensity_of_equation hJ (hcr z hz)) hlim hbound
  obtain ⟨d, -, harea, hnonconst⟩ := exists_holomorphicDisc_of_finite_area_halfPlane
    hω hclosed hJ hL hu hcr hub hi
  exact ⟨d, hnonconst hnc, harea.le.trans hle, harea⟩

/-- At the first positive disc area, a nonconstant half-plane limit with local
area budget at most that area compactifies to a disc of exactly the full area. -/
theorem exists_full_area_disc_of_halfPlane_local_area_limits
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' j)
    {u : ℂ → M} {e : ℕ → ℂ → ℝ} {A : ℝ}
    (hdisc : ∀ d : Floer.HolomorphicDisc I (range j) J,
      d.val.Nonconstant → A ≤ d.val.area form)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u boundaryHalfPlane)
    (hcr : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (hub : ∀ z : ℂ, z.im = 0 → u z ∈ range j)
    (hnc : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, u x ≠ u y)
    (hlim : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop
        (𝓝 (∫ z in K, boundaryAreaDensity form u boundaryHalfPlane z)))
    (hbound : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
      ∀ᶠ n in atTop, (∫ z in K, e n z) ≤ A) :
    ∃ d : Floer.HolomorphicDisc I (range j) J, d.val.Nonconstant ∧ d.val.area form = A := by
  obtain ⟨d, hnc, hle, -⟩ := exists_disc_of_halfPlane_local_area_limits
    hω hclosed hJ hL hu hcr hub hnc hlim hbound
  exact ⟨d, hnc, le_antisymm hle (hdisc d hnc)⟩

end JainFirst.StableExtraction
