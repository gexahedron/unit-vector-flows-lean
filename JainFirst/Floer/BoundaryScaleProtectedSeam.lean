module

public import JainFirst.Floer.BoundaryScaleCompactSeam
import all JainFirst.Floer.BoundaryScaleCompactSeam
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripClassCore

/-!
# A finite boundary seam with a protected closed footprint

The actual target contraction can be supported away from a protected
closed footprint. Anywhere it changes the square, the new value lies
in the controlled small target chart. This relative control lets the
cut-out rectangle retain the actual original strip on its core.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- Pin the seam at the actual node, fix the protected closed domain,
and bound every changed value by the actual small chart contraction. -/
theorem exists_signedSquare_lower_compactSeam_controlled {M : Type} [MetricSpace M]
    {L₀ L₁ : Set M} (f : C(Square, M))
    (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁)
    {q : M} {δ η : ℝ} (T : C(CI × ball q δ, M))
    (hT₀ : ∀ x, T (0,x) = x.val) (hT₁ : ∀ x, T (1,x) = q)
    (hTL : ∀ τ x, x.val ∈ L₀ → T (τ,x) ∈ L₀)
    (hTη : ∀ τ x, dist (T (τ,x)) q < η)
    (A Z : Set Square) (hA : IsCompact A) (hAn : A.Nonempty) (hZ : IsClosed Z)
    (hAU : A ⊆ lowerPatchChartRegion f q δ ∩ Zᶜ) :
    ∃ (g : C(Square,M)) (hg₀ : ∀ s, g (s,0) ∈ L₀) (hg₁ : ∀ s, g (s,1) ∈ L₁),
      (∀ z ∉ lowerPatchChartRegion f q δ ∩ Zᶜ, g z = f z) ∧ (∀ z ∈ A, g z = q) ∧
      (∀ z, g z = f z ∨ dist (g z) q < η) ∧
      signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ =
        signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  classical
  obtain ⟨r, hr, hR⟩ := hA.exists_thickening_subset_open
    ((isOpen_lowerPatchChartRegion f q δ).inter hZ.isOpen_compl) hAU
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let K := {z : Square | infDist z A ≤ ρ}
  let V := {z : Square | ρ ≤ infDist z A}
  have hK : IsClosed K := isClosed_le (continuous_infDist_pt A) continuous_const
  have hV : IsClosed V := isClosed_le continuous_const (continuous_infDist_pt A)
  have hCover : K ∪ V = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    exact le_total (infDist z A) ρ
  have hKU : K ⊆ lowerPatchChartRegion f q δ ∩ Zᶜ := fun z hz ↦ hR <|
    (mem_thickening_iff_infDist_lt hAn).2 (hz.trans_lt (half_lt_self hr))
  let b (z : Square) := max 0 (1 - infDist z A / ρ)
  have hb (z : Square) : b z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg infDist_nonneg hρ.le))⟩
  have hbc : Continuous b := continuous_const.max
    (continuous_const.sub ((continuous_infDist_pt A).div_const ρ))
  let θ : C(Square,CI) := ⟨fun z ↦ ⟨b z, hb z⟩, hbc.subtype_mk hb⟩
  have hVzero (z : Square) (hz : z ∈ V) : θ z = 0 := by
    apply Subtype.ext
    change ρ ≤ infDist z A at hz
    change max 0 (1 - infDist z A / ρ) = 0
    exact max_eq_left (sub_nonpos.2 ((le_div_iff₀ hρ).2 (by simpa only [one_mul] using hz)))
  have hZero (z : Square) (hz : z ∉ lowerPatchChartRegion f q δ ∩ Zᶜ) : θ z = 0 := by
    apply hVzero z
    have H : z ∉ K := fun h ↦ hz (hKU h)
    change ¬ infDist z A ≤ ρ at H
    exact le_of_not_ge H
  have hLeft (t : CI) : θ (0,t) = 0 := by
    apply hZero
    intro H
    have h : (0 : ℝ) < (((0 : CI) : ℝ)) := H.1.1
    simp at h
  have hRight (t : CI) : θ (1,t) = 0 := by
    apply hZero
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.1.2.1
    simp at h
  have hUpper (s : CI) : θ (s,1) = 0 := by
    apply hZero
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.1.2.2.1
    simp at h
  have hNear : MapsTo f K (ball q δ) := fun _ hz ↦ (hKU hz).1.2.2.2
  have hSeamOne (z : Square) (hz : z ∈ A) : θ z = 1 := by
    apply Subtype.ext
    change max 0 (1 - infDist z A / ρ) = 1
    simp [infDist_zero_of_mem hz]
  let β (p : CI × Square) : CI :=
    ⟨(p.1 : ℝ) * (θ p.2 : ℝ), mul_nonneg p.1.property.1 (θ p.2).property.1,
      (mul_le_of_le_one_left (θ p.2).property.1 p.1.property.2).trans (θ p.2).property.2⟩
  have hβ : Continuous β := by
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (θ.continuous.comp continuous_snd))).subtype_mk _
  have hβzero (p : CI × Square) (h : θ p.2 = 0) : β p = 0 := by
    apply Subtype.ext
    change (p.1 : ℝ) * (θ p.2 : ℝ) = 0
    simp only [h, Set.Icc.coe_zero, mul_zero]
  let U := (Prod.snd : CI × Square → Square) ⁻¹' K
  let W := (Prod.snd : CI × Square → Square) ⁻¹' V
  let HK (p : U) : M := T (β p.val, ⟨f p.val.2, hNear p.property⟩)
  let H (p : CI × Square) : M := if hp : p.2 ∈ K then HK ⟨p,hp⟩ else f p.2
  have hH₀ (p : CI × Square) (hp : θ p.2 = 0) : H p = f p.2 := by
    by_cases h : p.2 ∈ K
    · simp only [H, dite_eq_left h, HK, hβzero p hp, hT₀]
    · simp only [H, dite_eq_right h]
  have hU (p : U) : H p.val = HK p := by
    have hp : p.val.2 ∈ K := p.property
    simp only [H, dite_eq_left hp]
  have hWK : Continuous HK := by
    have hF : Continuous (fun p : U ↦ f p.val.2) :=
      f.continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact T.continuous.comp (((hβ.comp continuous_subtype_val).prodMk (hF.subtype_mk _)))
  have hH_U : ContinuousOn H U := continuousOn_iff_continuous_domRestrict.2
    (hWK.congr fun p ↦ (hU p).symm)
  have hH_W : ContinuousOn H W :=
    (f.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦ hH₀ p (hVzero p.2 hp)
  have hWcover : U ∪ W = univ := by
    change (Prod.snd ⁻¹' K) ∪ (Prod.snd ⁻¹' V) = _
    rw [← preimage_union, hCover, preimage_univ]
  have hH : Continuous H := continuousOn_univ.1 (hWcover ▸
    hH_U.union_of_isClosed hH_W (hK.preimage continuous_snd) (hV.preimage continuous_snd))
  let F : C(CI × Square, M) := ⟨H, hH⟩
  let g : C(Square, M) := F.comp ((ContinuousMap.const _ (1 : CI)).prodMk (ContinuousMap.id _))
  have hFzero (z : Square) : F (0,z) = f z := by
    by_cases h : z ∈ K
    · have hβ0 : β (0,z) = 0 := by
        apply Subtype.ext
        exact zero_mul _
      change H (0,z) = f z
      simp only [H, dite_eq_left h, HK, hβ0, hT₀]
    · change H (0,z) = f z
      simp only [H, dite_eq_right h]
  have hFlabel (τ s : CI) : F (τ,(s,0)) ∈ L₀ := by
    by_cases h : (s,0) ∈ K
    · change H (τ,(s,0)) ∈ L₀
      simp only [H, dite_eq_left h, HK]
      exact hTL _ _ (hf₀ s)
    · change H (τ,(s,0)) ∈ L₀
      simpa only [H, dite_eq_right h] using hf₀ s
  have hg₀ (s : CI) : g (s,0) ∈ L₀ := hFlabel 1 s
  have hg₁ (s : CI) : g (s,1) ∈ L₁ := by
    change H (1,(s,1)) ∈ L₁
    exact (hH₀ (1,(s,1)) (hUpper s)).symm ▸ hf₁ s
  let hom : f.Homotopy g := ⟨F, hFzero, fun _ ↦ rfl⟩
  have hNode (z : Square) (hz : θ z = 1) : g z = q := by
    have hZ : z ∈ K := by
      have HZ : z ∈ K ∪ V := by rw [hCover]; exact mem_univ _
      rcases HZ with hk | hv
      · exact hk
      · exact (zero_ne_one ((hVzero z hv).symm.trans hz)).elim
    have hβ1 : β (1,z) = 1 := by
      apply Subtype.ext
      change (1 : ℝ) * (θ z : ℝ) = 1
      simp only [hz, Set.Icc.coe_one, mul_one]
    change H (1,z) = q
    simp only [H, dite_eq_left hZ, HK, hβ1, hT₁]
  refine ⟨g,hg₀,hg₁,fun z hz ↦ hH₀ (1,z) (hZero z hz),
    fun z hz ↦ hNode z (hSeamOne z hz), ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ K
    · right
      change dist (H (1,z)) q < η
      simp only [H, dite_eq_left hz, HK]
      exact hTη _ _
    · left
      change H (1,z) = f z
      simp only [H, dite_eq_right hz]
  · exact signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
      f g hf₀ hf₁ hg₀ hg₁ hom (signedSquareEnd f 0) (signedSquareEnd f 1) hFlabel
      (fun τ s ↦ by
        change H (τ,(s,1)) ∈ L₁
        exact (hH₀ (τ,(s,1)) (hUpper s)).symm ▸ hf₁ s)
      (fun τ t ↦ hH₀ (τ,(0,t)) (hLeft t)) (fun τ t ↦ hH₀ (τ,(1,t)) (hRight t))

end JainFirst.Floer
