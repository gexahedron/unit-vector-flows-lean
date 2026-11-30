module

public import JainFirst.StripEndscDarboux
public import JainFirst.StripEndscEnergy
public import JainFirst.StripEndscMeanValue
import all JainFirst.StripEnergyClass
import all JainFirst.StripEndEnergy
import all TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exponential C¹ decay of unperturbed strips at transverse ends

The area identity and the transverse slice gap give exponential decay of the area.
The interior and two boundary mean-value bounds transfer that decay to the full
coordinate derivative. The transverse slice inequality then controls the values.
The negative end follows by reversing both source coordinates and swapping the labels.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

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

private theorem norm_boundaryStandardComplex {n : ℕ} (v : BoundaryCoordinates n) :
    ‖boundaryStandardComplex n v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(boundaryStandardComplex n v).ofLp.1‖ ^ 2 +
    ‖(boundaryStandardComplex n v).ofLp.2‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2
  rw [boundaryStandardComplex_ofLp]
  simp [add_comm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem stripEnd_coordinate_area_eq {n : ℕ} {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hψ : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = stripEndSymplecticForm n
        (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
        (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 2 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    {a : ℝ} (hmap : MapsTo u (Ici a ×ˢ T) ψ.source) :
    let Q := Ici a ×ˢ T
    let D := fderivWithin ℝ (ψ ∘ u) Q
    ContDiffOn ℝ 2 (ψ ∘ u) Q ∧ ∀ z ∈ Q,
      (D z e₂ = J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z)) (D z e₁)) ∧
      stripSymplecticAreaDensity form u z = stripEndSymplecticForm n (D z e₁) (D z e₂) := by
  let V := BoundaryCoordinates n
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ (ψ ∘ u) Q
  have hsub : Q ⊆ S := prod_mono (subset_univ _) le_rfl
  have hQ := (uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one
  refine ⟨contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le (by simp)).comp (hu.mono hsub) hmap), fun z hz ↦ ?_⟩
  have hdψ := ψ.mdifferentiableAt (by simp) (hmap hz)
  have hdu := hu.mdifferentiableOn (by norm_num) z (hsub hz)
  have hD : D z = (mfderiv I 𝓘(ℝ, V) ψ (u z)).comp (mfderivWithin P I u S z) := by
    have h := (hdψ.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hdu.hasMFDerivWithinAt.mono hsub)).mfderivWithin (hQ.uniqueMDiffOn z hz)
    rwa [mfderivWithin_eq_fderivWithin] at h
  have hJ := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph (hmap hz)
    hdψ (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hmap hz)))
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
  have hd (w : ℝ × ℝ) : D z w = (mfderiv I 𝓘(ℝ, V) ψ (u z)
      (mfderivWithin P I u S z w) : V) := congrArg (fun L : (ℝ × ℝ) →L[ℝ] V ↦ L w) hD
  refine ⟨?_, ?_⟩
  · change D z e₂ = J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z)) (D z e₁)
    rw [hd e₂, hd e₁, hcr z (hsub hz)]
    exact congrArg (fun L : TangentSpace I (u z) →L[ℝ] V ↦ L (mfderivWithin P I u S z e₁)) hJ
  · change stripSymplecticAreaDensity form u z = stripEndSymplecticForm n (D z e₁) (D z e₂)
    rw [hd e₁, hd e₂]
    exact (form.eval₂_apply _ _ _).symm.trans (hψ _ (hmap hz) _ _)

private theorem exists_stripEndC1_le_exp_atTop_of_integrable
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Compatible J) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    (hb₀ : ∀ s : ℝ, u (s, 0) ∈ range i₀) (hb₁ : ∀ s : ℝ, u (s, 1) ∈ range i₁)
    (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) S) :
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
  obtain ⟨K, hK, hmean⟩ := exists_stripEnd_meanValue hJ.tames ψ hxψ χ₀ hx₀ hχ₀ hstd₀
    χ₁ (hx.symm ▸ hx₁) hχ₁ hstd₁ hu hcr hb₀ hb₁ hlim he
  obtain ⟨γ, hgap⟩ := exists_isStripSpectralGap (J₀ := J₀) norm_boundaryStandardComplex hdisj
  refine ⟨ψ, P₁, hxψ, hψ₀, hψL₀, hψL₁, hdisj, hform, hJ₀, γ, hgap.1, hgap, ?_⟩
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem stripEnd_cr_of_pseudoholomorphic {J : SmoothAlmostComplexStructure I M}
    {u : ℝ × ℝ → M}
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S) :
    ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁) :=
  fun z hz ↦ by
    have h := (hph z hz).mfderivWithin_apply_commute
      ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one).uniqueMDiffOn z hz) e₁
    simpa only [SmoothAlmostComplexStructure.product_apply, Prod.snd, Prod.fst, neg_zero] using h

/-- A finite-energy unperturbed strip converging uniformly to a transverse intersection has
exponential C¹ decay in simultaneous Darboux coordinates at its positive end. Every positive
rate strictly below the exhibited spectral lower bound is allowed. -/
theorem exists_stripEndC1_le_exp_atTop
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Compatible J) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s : ℝ, u (s, 0) ∈ range i₀) (hb₁ : ∀ s : ℝ, u (s, 1) ∈ range i₁)
    (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)))
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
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
        ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-δ * s) :=
  exists_stripEndC1_le_exp_atTop_of_integrable hω hJ hL₀ hL₁ hx htrans hu
    (stripEnd_cr_of_pseudoholomorphic hph) hb₀ hb₁ hlim
    (integrableOn_stripSymplecticAreaDensity_and_energy_eq hJ.tames (hu.of_le (by norm_num))
      hph hfin).1

private def reverseStrip (z : ℝ × ℝ) : ℝ × ℝ := (0, 1) - z

private theorem reverseStrip_apply (s t : ℝ) : reverseStrip (s, t) = (-s, 1 - t) := by
  change (0 - s, 1 - t) = (-s, 1 - t)
  rw [zero_sub]

private theorem reverseStrip_mem {z : ℝ × ℝ} : reverseStrip z ∈ S ↔ z ∈ S := by
  obtain ⟨s, t⟩ := z
  rw [reverseStrip_apply]
  change ((-s) ∈ (univ : Set ℝ) ∧ 1 - t ∈ T) ↔ (s ∈ (univ : Set ℝ) ∧ t ∈ T)
  simp only [mem_univ, true_and, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem reverseStrip_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt reverseStrip (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
  (hasFDerivAt_id z).const_sub (0, 1)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem stripEnd_reflected_area_and_cr {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) S) :
    let v := u ∘ reverseStrip
    ContMDiffOn P I 3 v S ∧
      (∀ z ∈ S, mfderivWithin P I v S z e₂ = J (v z) (mfderivWithin P I v S z e₁)) ∧
      IntegrableOn (stripSymplecticAreaDensity form v) S := by
  let v := u ∘ reverseStrip
  have hR : MapsTo reverseStrip S S := fun _ hz ↦ reverseStrip_mem.mpr hz
  have hR' : ContMDiffOn P P 3 reverseStrip S :=
    (show ContDiff ℝ 3 reverseStrip from contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
  have hD (z : ℝ × ℝ) (hz : z ∈ S) (w : ℝ × ℝ) :
      mfderivWithin P I v S z w = -mfderivWithin P I u S (reverseStrip z) w := by
    have hd := (hu.mdifferentiableOn (by norm_num) _ (hR hz)).hasMFDerivWithinAt.comp z
      (reverseStrip_hasFDerivAt z).hasMFDerivAt.hasMFDerivWithinAt hR
    rw [hd.mfderivWithin ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one).uniqueMDiffOn z hz)]
    let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (u (reverseStrip z)) :=
      mfderivWithin P I u S (reverseStrip z)
    exact map_neg A w
  refine ⟨hu.comp hR' hR, fun z hz ↦ ?_, ?_⟩
  · rw [hD z hz, hD z hz]
    exact (congrArg Neg.neg (hcr _ (hR hz))).trans
      (map_neg (J.toEndomorphism (u (reverseStrip z))) _).symm
  · have hE (z : ℝ × ℝ) (hz : z ∈ S) :
        stripSymplecticAreaDensity form v z =
          stripSymplecticAreaDensity form u (reverseStrip z) := by
      simp only [stripSymplecticAreaDensity, hD z hz, ← SmoothBundleForm.eval₂_apply,
        SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]
      rfl
    have hmp : MeasurePreserving reverseStrip volume volume := by
      rw [Measure.volume_eq_prod]
      have hcoord (b : ℝ) : MeasurePreserving (fun s : ℝ ↦ b - s) volume volume := by
        simpa only [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left volume b).comp
            (Measure.measurePreserving_neg (volume : Measure ℝ))
      exact (hcoord 0).prod (hcoord 1)
    have hEmb : MeasurableEmbedding reverseStrip := by
      have h : MeasurableEmbedding (fun z : ℝ × ℝ ↦ (0, 1) + -z) :=
        (Homeomorph.addLeft ((0, 1) : ℝ × ℝ)).toMeasurableEquiv.measurableEmbedding.comp
          (Homeomorph.neg (ℝ × ℝ)).toMeasurableEquiv.measurableEmbedding
      rw [show reverseStrip = _ from funext (fun z ↦ sub_eq_add_neg (0, 1) z)]
      exact h
    have hrs : reverseStrip ⁻¹' S = S := Set.ext fun _ ↦ reverseStrip_mem
    have hmp' := hmp.restrict_preimage_emb hEmb S
    rw [hrs] at hmp'
    have hi : IntegrableOn (stripSymplecticAreaDensity form u ∘ reverseStrip) S :=
      (hmp'.integrable_comp_emb hEmb).mpr he
    exact hi.congr_fun (fun z hz ↦ (hE z hz).symm) (MeasurableSet.univ.prod measurableSet_Icc)

/-- A finite-energy unperturbed strip converging uniformly to a transverse intersection has
exponential C¹ decay in simultaneous Darboux coordinates at its negative end. The two
boundary labels exchange roles under the orientation-preserving reversal of the strip. -/
theorem exists_stripEndC1_le_exp_atBot
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Compatible J) {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s : ℝ, u (s, 0) ∈ range i₀) (hb₁ : ∀ s : ℝ, u (s, 1) ∈ range i₁)
    (hlim : Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 (i₁ q)))
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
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
        ∀ δ : ℝ, 0 < δ → δ < γ → ∃ C > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧
            ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (δ * s) := by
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
  obtain ⟨ψ, P₀, hxs, hψ₀, hψL₁, hψL₀, hd, hform, hJ₀, γ, hγ, hgap, hdecay⟩ :=
    exists_stripEndC1_le_exp_atTop_of_integrable hω hJ hL₁ hL₀ hx.symm htrans.symm hv hvcr
      hv₀ hv₁ hvlim hve
  refine ⟨ψ, P₀, hxs, hψ₀, hψL₀, hψL₁, hd.symm, hform, hJ₀, γ, hγ, hgap, ?_⟩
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

end JainFirst
