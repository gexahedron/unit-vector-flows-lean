module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionEquation
public import JainFirst.Floer.V4.PolygonCharts.HalfStripAutonomousTailC1

/-! The common (C^1) estimate on an original negative polygon half-strip. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "R" => halfStripReflection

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

/-- The actual negative half-strip has a common chart and spectral gap from
its two original transverse boundary embeddings. -/
theorem exists_common_halfStripC1_chart_atBot
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Compatible J) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap)) :
    let n := finrank ℝ F₁
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (P₀ : Submodule ℝ (BoundaryCoordinates n)),
      i₁ q ∈ ψ.source ∧ ψ (i₁ q) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) P₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₁) (boundaryPlane n) ∧
      Disjoint P₀ (boundaryPlane n) ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
        form.eval₂ y v w = stripEndSymplecticForm n (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
          (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w)) ∧
      J.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex n ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex n) (boundaryPlane n) P₀ γ ∧
        ∀ (a : ℝ) (u : ℝ × ℝ → M), ContMDiffOn P I ∞ u (Iic (-a) ×ˢ T) →
          (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, mfderivWithin P I u S (s, t) (0, 1) =
            J (u (s, t)) (mfderivWithin P I u S (s, t) (1, 0))) →
          (∀ s ≤ -a, u (s, 0) ∈ range i₀) → (∀ s ≤ -a, u (s, 1) ∈ range i₁) →
          Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 (i₁ q)) →
          IntegrableOn (stripSymplecticAreaDensity form u) (Iic (-a) ×ˢ T) →
          ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (δ * s) := by
  obtain ⟨ψ, P₀, hxψ, hψ₀, hψL₁, hψL₀, hdisj, hform, hJ₀, γ, hγ, hgap, htail⟩ :=
    exists_common_halfStripC1_chart_atTop hω hJ hL₁ hL₀ hx.symm htrans.symm
  refine ⟨ψ, P₀, hxψ, hψ₀, hψL₀, hψL₁, hdisj.symm, hform, hJ₀, γ, hγ, hgap, ?_⟩
  intro a u hu hcr hb₀ hb₁ hlim he δ hδ hδγ
  let v := u ∘ R
  have hv₀ (s : ℝ) (hs : a ≤ s) : v (s, 0) ∈ range i₁ := by
    simpa only [v, Function.comp_apply, halfStripReflection_apply, sub_zero] using
      hb₁ (-s) (neg_le_neg hs)
  have hv₁ (s : ℝ) (hs : a ≤ s) : v (s, 1) ∈ range i₀ := by
    simpa only [v, Function.comp_apply, halfStripReflection_apply, sub_self] using
      hb₀ (-s) (neg_le_neg hs)
  obtain ⟨C, hC, hbound⟩ := htail a v (contMDiffOn_comp_halfStripReflection hu)
    (eventually_halfStripReflection_cr_closed J tendsto_neg_atTop_atBot hcr)
    hv₀ hv₁ (tendsto_comp_halfStripReflection hlim)
    (integrableOn_stripAreaDensity_comp_halfStripReflection form he) δ hδ hδγ
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with s hs
  intro t ht
  have ht' := halfStripReflection_time_mem ht
  have hr : R (-s, 1 - t) = (s, t) := by simp
  have hb := hs (1 - t) ht'
  have hd := norm_fderivWithin_comp_halfStripReflection (ψ ∘ u)
    (z := (-s, 1 - t)) ⟨mem_univ _, ht'⟩
  change ‖fderivWithin ℝ (ψ ∘ v) S (-s, 1 - t)‖ = _ at hd
  rw [hr] at hd
  change u (R (-s, 1 - t)) ∈ ψ.source ∧
    ‖ψ (u (R (-s, 1 - t)))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (-s, 1 - t)‖ ≤
      C * Real.exp (-δ * (-s)) at hb
  simpa only [hr, hd, neg_mul_neg] using hb

end JainFirst.Native.Slice.Block
