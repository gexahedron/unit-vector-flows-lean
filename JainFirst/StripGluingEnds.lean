module

public import JainFirst.StripGluingChartBounds

/-!
# Common-chart pregluing from the strip-end decay theorem

For a fixed compatible almost complex structure, `StripEndsc` supplies possibly different
Darboux charts and spectral rates on the two components. We choose one positive rate below
both gaps, move the negative-end estimate to the positive-end chart, and obtain one common
exponential constant. The resulting pregluing is smooth and preserves both boundaries.

This assembles actual finite-energy strip ends; coordinate decay is not an additional
premise. Fredholm realization and nonlinear correction are still required for holomorphic
gluing, as is extension of the end-decay input to general time-dependent strip data.
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

variable {E F₀ F₁ H H₀ H₁ M N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Actual finite-energy holomorphic strips meeting at a transverse Lagrangian intersection
have one common chart, rate, and `C¹` end constant for smooth boundary-preserving pregluing.
This theorem assumes a fixed target structure and uses within-strip derivatives throughout. -/
theorem exists_commonChart_pregluing_of_stripEnds
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap)) {u v : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ v (univ ×ˢ Icc (0 : ℝ) 1))
    (hphu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u
      (univ ×ˢ Icc (0 : ℝ) 1))
    (hphv : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J v
      (univ ×ˢ Icc (0 : ℝ) 1))
    (hu₀ : ∀ s, u (s, 0) ∈ range i₀) (hu₁ : ∀ s, u (s, 1) ∈ range i₁)
    (hv₀ : ∀ s, v (s, 0) ∈ range i₀) (hv₁ : ∀ s, v (s, 1) ∈ range i₁)
    (hlimu : Tendsto u (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (i₀ p)))
    (hlimv : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (i₀ p)))
    (hfinu : stripMetricEnergy form J u ≠ ⊤) (hfinv : stripMetricEnergy form J v ≠ ⊤) :
    let n := finrank ℝ F₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      i₀ p ∈ ψ.source ∧ ψ (i₀ p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₁) P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      ∃ δ > 0, ∃ C > 0,
        (∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψ.source ∧
          ‖ψ (u (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ u) (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
              C * Real.exp (-δ * s)) ∧
        (∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ ψ.source ∧
          ‖ψ (v (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ v) (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
              C * Real.exp (δ * s)) ∧
        ∀ᶠ R : ℝ in atTop,
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
            (chartPreglue ψ.toOpenPartialHomeomorph u v R) (univ ×ˢ Icc (0 : ℝ) 1) ∧
          (∀ s, chartPreglue ψ.toOpenPartialHomeomorph u v R (s, 0) ∈ range i₀) ∧
          ∀ s, chartPreglue ψ.toOpenPartialHomeomorph u v R (s, 1) ∈ range i₁ := by
  obtain ⟨ψ, P₁, hψ, hψ₀, hflat₀, hflat₁, hdisj, _, _, γu, hγu, _, hdecayu⟩ :=
    exists_stripEndC1_le_exp_atTop hω hJ hL₀ hL₁ hx htrans (hu.of_le (by simp)) hphu
      hu₀ hu₁ hlimu hfinu
  have hlimv' : Tendsto v (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (i₁ q)) := by
    rw [← hx]
    exact hlimv
  obtain ⟨χ, _, hχ, hχ₀, _, _, _, _, _, γv, hγv, _, hdecayv⟩ :=
    exists_stripEndC1_le_exp_atBot hω hJ hL₀ hL₁ hx htrans (hv.of_le (by simp)) hphv
      hv₀ hv₁ hlimv' hfinv
  let δ := min γu γv / 2
  have hδ : 0 < δ := div_pos (lt_min hγu hγv) (by norm_num)
  have hδu : δ < γu := by
    have := min_le_left γu γv
    dsimp [δ]
    linarith
  have hδv : δ < γv := by
    have := min_le_right γu γv
    dsimp [δ]
    linarith
  obtain ⟨Cu, hCu, hCu'⟩ := hdecayu δ hδ hδu
  obtain ⟨Cv, hCv, hCv'⟩ := hdecayv δ hδ hδv
  have hχa : i₀ p ∈ χ.source := by rw [hx]; exact hχ
  have hχa₀ : χ (i₀ p) = 0 := by rw [hx]; exact hχ₀
  obtain ⟨Av, hAv, hAv'⟩ := exists_exp_end_bound_changeChart χ ψ hχa hψ hχa₀ hψ₀
    (hv.of_le (by simp)) hlimv hCv (fun s ↦ δ * s)
    (hCv'.mono fun _ hs t ht ↦ (hs t ht).2)
  refine ⟨ψ, P₁, hψ, hψ₀, hflat₀, hflat₁, hdisj, δ, hδ, max Cu Av,
    hCu.trans_le (le_max_left _ _), ?_, ?_, ?_⟩
  · filter_upwards [hCu'] with s hs
    intro t ht
    exact ⟨(hs t ht).1, (hs t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))⟩
  · filter_upwards [hAv'] with s hs
    intro t ht
    exact ⟨(hs t ht).1, (hs t ht).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩
  · filter_upwards [eventually_contMDiffOn_chartPreglue ψ hψ hψ₀ hu hv hlimu hlimv,
      eventually_chartPreglue_boundary ψ.toOpenPartialHomeomorph hψ hψ₀ hlimu hlimv
        (range i₀) (range i₁) (boundaryPlane _) P₁ hflat₀ hflat₁ hu₀ hu₁ hv₀ hv₁]
      with R hs hb
    exact ⟨hs, hb.1, hb.2⟩

end JainFirst.StripGluing
