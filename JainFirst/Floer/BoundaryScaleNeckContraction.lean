module

public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.BoundaryScaleTargetContraction
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripClassCore

/-!
# Labelled contraction of a small actual boundary patch within a strip

A continuous cutoff supported in a physical small neck contracts that neck
to the marked value, using the genuine label-preserving target chart. The
two full exterior chord paths and the opposite label are fixed throughout.
This changes the representative by an actual labelled square homotopy,
not by assigning a class to a neck by definition.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- An actual small lower-side patch admits a class-preserving neck
contraction, with no change wherever its physical cutoff is zero. -/
theorem exists_signedSquare_lower_patch_neck_contraction {M : Type} [MetricSpace M]
    {L₀ L₁ : Set M} (f : C(Square, M))
    (hf₀ : ∀ s, f (s, 0) ∈ L₀) (hf₁ : ∀ s, f (s, 1) ∈ L₁)
    {q : M} {δ : ℝ} (T : C(CI × ball q δ, M))
    (hT₀ : ∀ x, T (0, x) = x.val) (hT₁ : ∀ x, T (1, x) = q)
    (hTL : ∀ τ x, x.val ∈ L₀ → T (τ, x) ∈ L₀)
    (K V : Set Square) (hK : IsClosed K) (hV : IsClosed V) (hCover : K ∪ V = univ)
    (hNear : MapsTo f K (ball q δ)) (θ : C(Square, CI))
    (hVzero : ∀ z ∈ V, θ z = 0)
    (hLeft : ∀ t, θ (0,t) = 0) (hRight : ∀ t, θ (1,t) = 0) (hUpper : ∀ s, θ (s,1) = 0) :
    ∃ (g : C(Square, M)) (hg₀ : ∀ s, g (s,0) ∈ L₀) (hg₁ : ∀ s, g (s,1) ∈ L₁),
      (∀ z, θ z = 0 → g z = f z) ∧ (∀ z, θ z = 1 → g z = q) ∧
      signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ =
        signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  classical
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
    rw [hH₀ _ (hUpper s)]
    exact hf₁ s
  let hom : f.Homotopy g := ⟨F, hFzero, fun _ ↦ rfl⟩
  refine ⟨g, hg₀, hg₁, fun z hz ↦ hH₀ (1,z) hz, ?_, ?_⟩
  · intro z hz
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
  exact signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
    f g hf₀ hf₁ hg₀ hg₁ hom (signedSquareEnd f 0) (signedSquareEnd f 1) hFlabel
    (fun τ s ↦ by
      change H (τ,(s,1)) ∈ L₁
      rw [hH₀ _ (hUpper s)]
      exact hf₁ s)
    (fun τ t ↦ hH₀ (τ,(0,t)) (hLeft t)) (fun τ t ↦ hH₀ (τ,(1,t)) (hRight t))

end JainFirst.Floer
