module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripCapArea
public import JainFirst.Floer.V4.PairExistence.StripAutonomousTailC1
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual half-strip end estimates

The common Darboux chart and spectral gap are chosen from the two actual
transverse boundary embeddings. The longitudinal cap supplies a smooth
whole-strip map of finite area without changing any tail values or jets.
No second asymptotic endpoint is required.
-/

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

/-- The actual positive half-strip has a common chart and a common positive
spectral gap, using only its original finite-area tail. -/
theorem exists_common_halfStripC1_chart_atTop
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Compatible J) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap)) :
    let n := finrank ℝ F₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      i₀ p ∈ ψ.source ∧ ψ (i₀ p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₁) P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
        form.eval₂ y v w = stripEndSymplecticForm n (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
          (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w)) ∧
      J.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex n ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex n) (boundaryPlane n) P₁ γ ∧
        ∀ (a : ℝ) (u : ℝ × ℝ → M), ContMDiffOn P I ∞ u (Ici a ×ˢ T) →
          (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, mfderivWithin P I u S (s, t) (0, 1) =
            J (u (s, t)) (mfderivWithin P I u S (s, t) (1, 0))) →
          (∀ s ≥ a, u (s, 0) ∈ range i₀) → (∀ s ≥ a, u (s, 1) ∈ range i₁) →
          Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)) →
          IntegrableOn (stripSymplecticAreaDensity form u) (Ici a ×ˢ T) →
          ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-δ * s) := by
  obtain ⟨ψ, P₁, hxψ, hψ₀, hψL₀, hψL₁, hdisj, hform, hJ₀, γ, hγ, hgap, htail⟩ :=
    exists_common_tailC1_chart_atTop hω hJ hL₀ hL₁ hx htrans
  refine ⟨ψ, P₁, hxψ, hψ₀, hψL₀, hψL₁, hdisj, hform, hJ₀, γ, hγ, hgap, ?_⟩
  intro a u hu hcr hb₀ hb₁ hlim he δ hδ hδγ
  let v := u ∘ positiveStripTailCapMap a
  have heq {z : ℝ × ℝ} (hz : a + 1 < z.1) : v =ᶠ[𝓝 z] u :=
    (positiveStripTailCapMap_eventuallyEq_id hz).fun_comp u
  have hvlim : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)) := by
    apply hlim.congr'
    apply eventually_prod_principal_iff.mpr
    filter_upwards [eventually_gt_atTop (a + 1)] with s hs t _
    exact (heq (z := (s, t)) hs).self_of_nhds.symm
  have hvcr : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0)) := by
    filter_upwards [hcr, eventually_gt_atTop (a + 1)] with s hs hsa t ht
    have hlocal := heq (z := (s, t)) hsa
    have hd := (hlocal.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq
      hlocal.self_of_nhds (I := P) (I' := I) (s := S)
    have hd' : (mfderivWithin P I v S (s, t) : (ℝ × ℝ) →L[ℝ] E) =
        mfderivWithin P I u S (s, t) := hd
    have hp : ((v (s, t), mfderivWithin P I v S (s, t)) :
        M × ((ℝ × ℝ) →L[ℝ] E)) = (u (s, t), mfderivWithin P I u S (s, t)) :=
      Prod.ext hlocal.self_of_nhds hd'
    have hJp := congrArg (fun p : M × ((ℝ × ℝ) →L[ℝ] E) ↦
      ((J.toEndomorphism p.1) (p.2 (1, 0)) : E)) hp
    exact (DFunLike.congr_fun hd' (0, 1)).trans ((hs t ht).trans hJp.symm)
  obtain ⟨C, hC, hbound⟩ := htail v
    ((contMDiffOn_comp_positiveStripTailCapMap hu).of_le (by simp)) hvcr
    (fun s ↦ hb₀ _ (le_positiveStripTailCap a s))
    (fun s ↦ hb₁ _ (le_positiveStripTailCap a s)) hvlim
    (integrableOn_stripAreaDensity_positiveStripTailCap form hu he) δ hδ hδγ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (a + 1)] with s hs hsa t ht
  have hlocal := heq (z := (s, t)) hsa
  have hd : fderivWithin ℝ (ψ ∘ v) S (s, t) = fderivWithin ℝ (ψ ∘ u) S (s, t) :=
    ((hlocal.fun_comp (ψ : M → BoundaryCoordinates (finrank ℝ F₀))).filter_mono
      nhdsWithin_le_nhds).fderivWithin_eq (congrArg ψ hlocal.self_of_nhds)
  have hb := hs t ht
  rw [hlocal.self_of_nhds, hd] at hb
  exact hb

end JainFirst.Native.Slice.Block
