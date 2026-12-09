module

public import JainFirst.Native.BlockF2Decay
import all JainFirst.Native.BlockF2Decay
import all JainFirst.StripEndsc
import all JainFirst.Native.BlockFTangents
import all JainFirst.Native.BlockFEnds
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SphereProduct
import all JainFirst.TiltedTorusTransverse
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Analysis.Calculus.FDeriv.Defs
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Set.Prod
import all Mathlib.Data.Set.Operations

/-!
# Common C¹ end charts for actual block strips

The Darboux and boundary charts and the spectral constant in the integrated end
proof depend only on the corner geometry. Moving that choice before the strip
quantifier gives one chart and one positive rate interval for every native strip
at a given corner. The proof reuses the integrated mean-value, area-tail and
value estimates. Constants and tail cutoffs may depend on the strip.

This is C¹ decay in one exhibited common chart. All-orders decay in every
permitted chart, as required by V2, is a further obligation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

section CommonChart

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

private theorem exists_common_endC1_chart_generic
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
        ∀ (u : ℝ × ℝ → M), ContMDiffOn P I 3 u S →
          (∀ z ∈ S, mfderivWithin P I u S z e₂ =
            J (u z) (mfderivWithin P I u S z e₁)) →
          (∀ s : ℝ, u (s, 0) ∈ range i₀) → (∀ s : ℝ, u (s, 1) ∈ range i₁) →
          Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)) →
          IntegrableOn (stripSymplecticAreaDensity form u) S →
          ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-δ * s) := by
  let n := finrank ℝ F₀
  let V := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  let J₀ := boundaryStandardComplex n
  obtain ⟨ψ, P₁, hxψ, hψ₀, hdisj, hP₀, hP₁, hψL₀, hψL₁, hform, hJ₀⟩ :=
    exists_stripEndDarbouxChart hω hJ hL₀ hL₁ hx htrans
  obtain ⟨χ₀, hx₀, _, hχ₀, _, hstd₀⟩ :=
    exists_lagrangianBoundaryChart hω.isNondegenerate hJ.tames hL₀ p
  obtain ⟨χ₁, hx₁, _, hχ₁, _, hstd₁⟩ :=
    exists_lagrangianBoundaryChart hω.isNondegenerate hJ.tames hL₁ q
  obtain ⟨γ, hgap⟩ := exists_isStripSpectralGap (J₀ := J₀) norm_boundaryStandardComplex hdisj
  refine ⟨ψ, P₁, hxψ, hψ₀, hψL₀, hψL₁, hdisj, hform, hJ₀, γ, hgap.1, hgap, ?_⟩
  intro u hu hcr hb₀ hb₁ hlim he
  obtain ⟨K, hK, hmean⟩ := exists_stripEnd_meanValue hJ.tames ψ hxψ χ₀ hx₀ hχ₀ hstd₀
    χ₁ (hx.symm ▸ hx₁) hχ₁ hstd₁ hu hcr hb₀ hb₁ hlim he
  intro δ hδ hδγ
  let c := δ / γ
  have hc : 0 < c := div_pos hδ hgap.1
  have hcγ : c * γ = δ := div_mul_cancel₀ _ hgap.1.ne'
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  let v := ψ ∘ u
  let e := stripSymplecticAreaDensity form u
  have h₀ : (0 : V) ∈ ψ.target := hψ₀ ▸ ψ.map_source hxψ
  have hA : ContinuousAt A 0 :=
    (J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn).continuousOn.continuousAt
      (ψ.open_target.mem_nhds h₀)
  have hv : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (0 : V)) := by
    rw [← hψ₀]
    exact (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hxψ)).continuousAt.tendsto.comp hlim
  have hnearA : ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓟 T, ‖A (v z) - J₀‖ ≤ 1 - c := by
    have hlimA := (hA.tendsto.comp hv).sub (tendsto_const_nhds (x := J₀))
    rw [show A 0 = J₀ from hJ₀, sub_self] at hlimA
    exact (hlimA.norm.eventually (gt_mem_nhds (by
      rw [norm_zero]; exact sub_pos.mpr ((div_lt_one hgap.1).mpr hδγ)))).mono fun _ h ↦ h.le
  have hsource : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, u (s, t) ∈ ψ.source :=
    eventually_prod_principal_iff.mp (hlim.eventually (ψ.open_source.mem_nhds hxψ))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_prod_principal_iff.mp
    ((hlim.eventually (ψ.open_source.mem_nhds hxψ)).and hnearA))
  have hamap : MapsTo u (Ici a ×ˢ T) ψ.source := fun z hz ↦ (ha z.1 hz.1 z.2 hz.2).1
  obtain ⟨hsmooth, htransport⟩ :=
    stripEnd_coordinate_area_eq ψ hform (hu.of_le (by norm_num)) hcr hamap
  let D := fderivWithin ℝ v (Ici a ×ˢ T)
  have hb₀' (s : ℝ) (hs : a ≤ s) : v (s, 0) ∈ boundaryPlane n :=
    (hψL₀ (hamap (show (s, (0 : ℝ)) ∈ Ici a ×ˢ T from ⟨hs, by simp⟩))).mpr (hb₀ s)
  have hb₁' (s : ℝ) (hs : a ≤ s) : v (s, 1) ∈ P₁ :=
    (hψL₁ (hamap (show (s, (1 : ℝ)) ∈ Ici a ×ˢ T from ⟨hs, by simp⟩))).mpr (hb₁ s)
  have hcoerc (z : ℝ × ℝ) (hz : z ∈ Ici a ×ˢ T) : c * ‖D z e₂‖ ^ 2 ≤ e z := by
    let w := D z e₂
    let w₀ := D z e₁
    have hzψ : v z ∈ ψ.target := ψ.map_source (hamap hz)
    have hJsq : A (v z) (A (v z) w₀) = -w₀ := by
      simpa only [A, SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
        (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
          hzψ (ψ.mdifferentiableAt (by simp) (ψ.map_target hzψ))
          (ψ.symm.mdifferentiableAt (by simp) hzψ) w₀
    have hw : w = A (v z) w₀ := (htransport z hz).1
    have hAw : A (v z) w = -w₀ := by rwa [hw]
    have hE : e z = σ w (A (v z) w) := by
      rw [hAw]
      calc
        e z = σ w₀ w := (htransport z hz).2
        _ = -σ w w₀ := (σ.neg_eq w w₀).symm
        _ = σ w (-w₀) := (map_neg (σ.toBilinForm w) w₀).symm
    have hJ₀sq : J₀ (J₀ w) = -w := by
      apply WithLp.ofLp_injective 2
      simp [J₀, boundaryStandardComplex_ofLp]
      exact Prod.ext rfl rfl
    have herror : |σ w ((A (v z) - J₀) w)| ≤ (1 - c) * ‖w‖ ^ 2 := by
      rw [show σ w ((A (v z) - J₀) w) = -⟪w, J₀ ((A (v z) - J₀) w)⟫_ℝ from
        stripEndSymplecticForm_eq_neg_inner _ _, abs_neg, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖w‖ * ‖J₀ ((A (v z) - J₀) w)‖ := norm_inner_le_norm _ _
        _ = ‖w‖ * ‖(A (v z) - J₀) w‖ := by rw [norm_boundaryStandardComplex]
        _ ≤ ‖w‖ * ((1 - c) * ‖w‖) := mul_le_mul_of_nonneg_left
          (((A (v z) - J₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right
            (ha z.1 hz.1 z.2 hz.2).2 (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    have hsplit : σ w (A (v z) w) = ‖w‖ ^ 2 + σ w ((A (v z) - J₀) w) := by
      change σ.toBilinForm w _ = _ + σ.toBilinForm w _
      rw [sub_apply, map_sub]
      have hg : σ w (J₀ w) = ‖w‖ ^ 2 := by
        rw [show σ w (J₀ w) = -⟪w, J₀ (J₀ w)⟫_ℝ from stripEndSymplecticForm_eq_neg_inner _ _,
          hJ₀sq, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
      change σ.toBilinForm w (J₀ w) = _ at hg
      rw [hg]
      ring
    rw [hE, hsplit]
    change c * ‖w‖ ^ 2 ≤ _
    linarith only [(abs_le.mp herror).1]
  have hdec := stripEnd_areaTail_le_exp_of_coercive (a := a) hc norm_boundaryStandardComplex
    (fun v w ↦ stripEndSymplecticForm_eq_neg_inner v w) hgap hP₀ hP₁ hsmooth hb₀' hb₁'
    (he.mono_set (prod_mono (subset_univ _) le_rfl)) (fun z hz ↦ (htransport z hz).2) hcoerc
  let B := K * (∫ z in Ici a ×ˢ T, e z) * Real.exp (2 * δ * (a + 1))
  have hD : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖fderivWithin ℝ v S (s, t)‖ ≤ (Real.sqrt (max 0 B) + 1) * Real.exp (-δ * s) := by
    filter_upwards [hmean, eventually_ge_atTop (a + 1)] with s hm hs
    intro t ht
    have h := (hm t ht).trans (mul_le_mul_of_nonneg_left
      (hdec (s - 1) (by linarith)) hK.le)
    rw [hcγ] at h
    have hsq : ‖fderivWithin ℝ v S (s, t)‖ ^ 2 ≤
        (Real.sqrt (max 0 B) * Real.exp (-δ * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_max_left 0 B)]
      calc
        _ ≤ B * Real.exp (-δ * s) ^ 2 := h.trans_eq (by
          have hscale : Real.exp (-(2 * δ) * (s - 1 - a)) =
              Real.exp (2 * δ * (a + 1)) * Real.exp (-δ * s) ^ 2 := by
            rw [pow_two, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [hscale]
          dsimp [B]
          ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))
  obtain ⟨C, hC, hbound⟩ := exists_stripEnd_value_add_deriv_le_exp (by positivity)
    hdisj (hsmooth.of_le (by norm_num)) hb₀' hb₁' hD
  exact ⟨C, hC, hsource.and hbound |>.mono fun _ hs t ht ↦ ⟨hs.1 t ht, hs.2 t ht⟩⟩

private theorem exists_common_endC1_chart_atBot_generic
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
        ∀ (u : ℝ × ℝ → M), ContMDiffOn P I 3 u S →
          IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S →
          (∀ s : ℝ, u (s, 0) ∈ range i₀) → (∀ s : ℝ, u (s, 1) ∈ range i₁) →
          Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 (i₁ q)) → stripMetricEnergy form J u ≠ ⊤ →
          ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (δ * s) := by
  obtain ⟨ψ, P₀, hxs, hψ₀, hψL₁, hψL₀, hd, hform, hJ₀, γ, hγ, hgap, hcommon⟩ :=
    exists_common_endC1_chart_generic hω hJ hL₁ hL₀ hx.symm htrans.symm
  refine ⟨ψ, P₀, hxs, hψ₀, hψL₀, hψL₁, hd.symm, hform, hJ₀, γ, hγ, hgap, ?_⟩
  intro u hu hph hb₀ hb₁ hlim hfin
  let v := u ∘ reverseStrip
  have he := (integrableOn_stripSymplecticAreaDensity_and_energy_eq hJ.tames
    (hu.of_le (by norm_num)) hph hfin).1
  obtain ⟨hv, hvcr, hve⟩ := stripEnd_reflected_area_and_cr hu
    (stripEnd_cr_of_pseudoholomorphic hph) he
  have hvlim : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (i₁ q)) := by
    have h : Tendsto (fun t : ℝ ↦ 1 - t) (𝓟 T) (𝓟 T) :=
      tendsto_principal_principal.2 (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact hlim.comp ((tendsto_neg_atTop_atBot.prodMap h).congr (fun ⟨s, t⟩ ↦
      (reverseStrip_apply s t).symm))
  have hv₀ (s : ℝ) : v (s, 0) ∈ range i₁ := by simpa [v, reverseStrip_apply] using hb₁ (-s)
  have hv₁ (s : ℝ) : v (s, 1) ∈ range i₀ := by simpa [v, reverseStrip_apply] using hb₀ (-s)
  have hdecay := hcommon v hv hvcr hv₀ hv₁ hvlim hve
  intro δ hδ hδγ
  obtain ⟨C, hC, hC'⟩ := hdecay δ hδ hδγ
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hC'] with s hs
  intro t ht
  have ht' : 1 - t ∈ T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hr : reverseStrip (-s, 1 - t) = (s, t) := by rw [reverseStrip_apply]; simp
  have h := hs (1 - t) ht'
  change u (reverseStrip (-s, 1 - t)) ∈ ψ.source ∧
    ‖ψ (u (reverseStrip (-s, 1 - t)))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (-s, 1 - t)‖ ≤ _ at h
  rw [hr] at h
  refine ⟨h.1, ?_⟩
  let g := ψ ∘ u
  have hg : DifferentiableWithinAt ℝ g S (s, t) :=
    ((ψ.mdifferentiableAt (by simp) h.1).comp_mdifferentiableWithinAt (s, t)
      (hu.mdifferentiableOn (by norm_num) (s, t) ⟨mem_univ _, ht⟩)).differentiableWithinAt
  have hg' : DifferentiableWithinAt ℝ g S (reverseStrip (-s, 1 - t)) := hr.symm ▸ hg
  have hD := (hg'.hasFDerivWithinAt.comp _ (reverseStrip_hasFDerivAt (-s, 1 - t)).hasFDerivWithinAt
    (fun z hz ↦ reverseStrip_mem.mpr hz)).fderivWithin
      ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht'⟩)
  rw [hr] at hD
  have hD' : fderivWithin ℝ (ψ ∘ v) S (-s, 1 - t) = -(fderivWithin ℝ g S (s, t)) := by
    rw [show (ψ ∘ v) = g ∘ reverseStrip from rfl, hD]
    exact ContinuousLinearMap.ext fun w ↦ by simp
  simpa only [hD', norm_neg, neg_mul_neg] using h.2

end CommonChart

/-- One simultaneous Darboux chart and one positive spectral interval work for
all native strips with this actual input corner. Both boundary lines are included. -/
theorem exists_common_inputC1_chart {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ (ψ : PartialDiffeomorph vertexModel 𝓘(ℝ, BoundaryCoordinates 3)
        (Fin 3 → UnitSphere) (BoundaryCoordinates 3) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates 3)),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) (boundaryPlane 3) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane 3) P₁ ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace vertexModel y,
        (sphereProductForm (Fin 3)).eval₂ y v w = stripEndSymplecticForm 3
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y v)
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y w)) ∧
      (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        boundaryStandardComplex 3 ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex 3) (boundaryPlane 3) P₁ γ ∧
        ∀ {output : Chord t} (u : Floer.Strip stripData (cornerChord p) output),
          ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in atTop,
          ∀ r ∈ Icc (0 : ℝ) 1, stripMap u.map (s, r) ∈ ψ.source ∧
            ‖ψ (stripMap u.map (s, r))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s, r)‖ ≤
                C * Real.exp (-rate * s) := by
  obtain ⟨a, ha⟩ := (range_lowerParam t).symm ▸ p.property.1
  obtain ⟨b, hb⟩ := range_upperParam.symm ▸ p.property.2
  have hn : finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [Module.finrank_pi_fintype]
  have h := exists_common_endC1_chart_generic (I := vertexModel)
    (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)) (lowerParam_lagrangian t) upperParam_lagrangian
    (ha.trans hb.symm) (embedded_corner_transverse ht0 ht p ha hb)
  dsimp only at h
  rw [hn] at h
  obtain ⟨ψ, Q, hp, hzero, hlo, hup, hd, hform, hJ, γ, hγ, hgap, hdec⟩ := h
  refine ⟨ψ, Q, ?_, ?_, ?_, ?_, hd, ?_, ?_, γ, hγ, hgap, ?_⟩
  · simpa only [ha] using hp
  · simpa only [ha] using hzero
  · simpa only [range_lowerParam] using hlo
  · simpa only [range_upperParam] using hup
  · convert hform using 1
  · convert hJ using 1
  · intro output u rate hrate hrateγ
    have hs := u.smooth.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
    rw [closedStrip_eq_prod] at hs
    have hph := strip_isPseudoholomorphicOn u
    rw [closedStrip_eq_prod] at hph
    have hlim := strip_tendsto_atInput u
    change Tendsto (stripMap u.map) _ (𝓝 p.val) at hlim
    rw [← ha] at hlim
    have he := (integrableOn_stripSymplecticAreaDensity_and_energy_eq
      (productStructure_compatible (Fin 3)).tames (hs.of_le (by norm_num)) hph
      (strip_metricEnergy_ne_top u)).1
    have heq := stripEnd_cr_of_pseudoholomorphic hph
    have hbound := hdec (stripMap u.map) hs heq (strip_lower_range u)
      (strip_upper_range u) hlim he rate hrate hrateγ
    obtain ⟨C, hC, hbound⟩ := hbound
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with s hs
    intro r hr
    refine ⟨(hs r hr).1, ?_⟩
    have hset : closedStrip = Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) := by
      ext z
      constructor
      · intro hz
        exact ⟨mem_univ _, hz⟩
      · intro hz
        exact hz.2
    rw [hset]
    exact (hs r hr).2

/-- A common negative-end chart and spectral interval work for all native strips
with this actual output corner, with the actual upper and lower boundary labels. -/
theorem exists_common_outputC1_chart {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ (ψ : PartialDiffeomorph vertexModel 𝓘(ℝ, BoundaryCoordinates 3)
        (Fin 3 → UnitSphere) (BoundaryCoordinates 3) ∞)
      (P₀ : Submodule ℝ (BoundaryCoordinates 3)),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) P₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage trine (boundaryPlane 3) ∧
      Disjoint P₀ (boundaryPlane 3) ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace vertexModel y,
        (sphereProductForm (Fin 3)).eval₂ y v w = stripEndSymplecticForm 3
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y v)
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y w)) ∧
      (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        boundaryStandardComplex 3 ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex 3) (boundaryPlane 3) P₀ γ ∧
        ∀ {input : Chord t} (u : Floer.Strip stripData input (cornerChord p)),
          ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in atBot,
          ∀ r ∈ Icc (0 : ℝ) 1, stripMap u.map (s, r) ∈ ψ.source ∧
            ‖ψ (stripMap u.map (s, r))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s, r)‖ ≤
                C * Real.exp (rate * s) := by
  obtain ⟨a, ha⟩ := (range_lowerParam t).symm ▸ p.property.1
  obtain ⟨b, hb⟩ := range_upperParam.symm ▸ p.property.2
  have hn : finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have h := exists_common_endC1_chart_atBot_generic (I := vertexModel)
    (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)) (lowerParam_lagrangian t) upperParam_lagrangian
    (ha.trans hb.symm) (embedded_corner_transverse ht0 ht p ha hb)
  dsimp only at h
  rw [hn] at h
  obtain ⟨ψ, Q, hp, hzero, hlo, hup, hd, hform, hJ, γ, hγ, hgap, hdec⟩ := h
  refine ⟨ψ, Q, ?_, ?_, ?_, ?_, hd, ?_, ?_, γ, hγ, hgap, ?_⟩
  · simpa only [hb] using hp
  · simpa only [hb] using hzero
  · simpa only [range_lowerParam] using hlo
  · simpa only [range_upperParam] using hup
  · convert hform using 1
  · convert hJ using 1
  · intro input u rate hrate hrateγ
    have hs := u.smooth.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
    rw [closedStrip_eq_prod] at hs
    have hph := strip_isPseudoholomorphicOn u
    rw [closedStrip_eq_prod] at hph
    have hlim := strip_tendsto_atOutput u
    change Tendsto (stripMap u.map) _ (𝓝 p.val) at hlim
    rw [← hb] at hlim
    have hbound := hdec (stripMap u.map) hs hph (strip_lower_range u)
      (strip_upper_range u) hlim (strip_metricEnergy_ne_top u) rate hrate hrateγ
    obtain ⟨C, hC, hbound⟩ := hbound
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with s hs
    intro r hr
    refine ⟨(hs r hr).1, ?_⟩
    have hset : closedStrip = Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) := by
      ext z
      constructor
      · intro hz
        exact ⟨mem_univ _, hz⟩
      · intro hz
        exact hz.2
    rw [hset]
    exact (hs r hr).2

end JainFirst.Native.Slice.Block
