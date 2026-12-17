module

public import JainFirst.StripGluingSmooth

/-!
# Common-chart smooth pregluing at a transverse Lagrangian intersection

The simultaneous Darboux chart is constructed from the actual transverse embeddings.
Uniform end convergence discharges its source and target conditions. Thus the two smooth
strips have an eventually smooth pregluing preserving both Lagrangian boundaries.

The compatible structure in this statement chooses coordinates only. The preglued maps
are not asserted to solve any strip equation; the strips' equation can use time-dependent
data. The Fredholm, nonlinear correction, and regularity steps remain separate obligations.
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

variable {E F₀ F₁ H H₀ H₁ M N₀ N₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Two smooth strips with the same transverse Lagrangian end have smooth common-chart
pregluing preserving both actual boundary embeddings. Every sufficiently large neck works.
The common flattened chart is a conclusion rather than an additional input. -/
theorem exists_smooth_boundary_pregluing
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Compatible J₀)
    {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    {u v : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ v (univ ×ˢ Icc (0 : ℝ) 1))
    (hu₀ : ∀ s, u (s, 0) ∈ range i₀) (hu₁ : ∀ s, u (s, 1) ∈ range i₁)
    (hv₀ : ∀ s, v (s, 0) ∈ range i₀) (hv₁ : ∀ s, v (s, 1) ∈ range i₁)
    (hlimu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (i₀ p)))
    (hlimv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (i₀ p))) :
    let n := finrank ℝ F₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      i₀ p ∈ ψ.source ∧ ψ (i₀ p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₁) P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      ∀ᶠ R : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
          (chartPreglue ψ.toOpenPartialHomeomorph u v R) (univ ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ s, chartPreglue ψ.toOpenPartialHomeomorph u v R (s, 0) ∈ range i₀) ∧
        ∀ s, chartPreglue ψ.toOpenPartialHomeomorph u v R (s, 1) ∈ range i₁ := by
  obtain ⟨ψ, P₁, hψ, hzero, hdisj, _, _, hflat₀, hflat₁, _, _⟩ :=
    exists_stripEndDarbouxChart hω hJ₀ hL₀ hL₁ hx htrans
  refine ⟨ψ, P₁, hψ, hzero, hflat₀, hflat₁, hdisj, ?_⟩
  filter_upwards [eventually_contMDiffOn_chartPreglue ψ hψ hzero hu hv hlimu hlimv,
    eventually_chartPreglue_boundary ψ.toOpenPartialHomeomorph hψ hzero hlimu hlimv
      (range i₀) (range i₁) (boundaryPlane _) P₁ hflat₀ hflat₁ hu₀ hu₁ hv₀ hv₁]
    with R hsmooth hboundary
  exact ⟨hsmooth, hboundary.1, hboundary.2⟩

end JainFirst.StripGluing
