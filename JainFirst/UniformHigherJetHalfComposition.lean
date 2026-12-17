/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.UniformHigherJetComposition
public import JainFirst.UniformHigherJetHalfProducts
import TauCeti.Analysis.Sobolev.Local.ChainRule.Continuity
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Uniform nonlinear composition bounds on upper-half windows

The constants are uniform over outer maps with bounded derivatives on the image.
The interior composition induction is run directly on the closed upper half-plane;
its derivative norms are realized on the interior because the edge has zero area.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

universe uF uG

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℂ} {p : ℝ≥0}

/-- Closing a half-window keeps its values in the closed upper half-plane. -/
private theorem closure_inter_setOf_im_nonneg_subset {Ω : Opens ℂ} {U : Set ℂ}
    (hUΩ : closure U ⊆ Ω) : closure (U ∩ {z | 0 ≤ z.im}) ⊆
    (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
  subset_inter ((closure_mono inter_subset_left).trans hUΩ)
    (closure_minimal inter_subset_right (isClosed_le continuous_const Complex.continuous_im))

omit [FiniteDimensional ℝ F] in
/-- The order-one case of `TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le`, in the form used
by the induction: `‖g ∘ u‖_{W^{1,p}(U)} ≤ C (1 + ‖u‖_{W^{1,p}(S)})` for every `g` with
`‖g‖ ≤ B` and `‖Dg‖ ≤ B` on `u(S)`, read as bounds for the derivatives of orders `0` and `1`. It
holds for every exponent. -/
private theorem exists_eLpNormWkp_one_comp_le_one_add_of_norm_le_on_set {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (B : ℝ≥0) {U S : Set ℂ}
    (hU : IsCompact (closure U)) (hUS : closure U ⊆ S) :
    ∃ C : ℝ≥0, ∀ (g : F → G) (W : Set F) (u : ℂ → F), IsOpen W → ContDiffOn ℝ 1 g W →
      ContinuousOn u S → MapsTo u S W → (∀ z ∈ S, ∀ i ≤ 1, ‖iteratedFDeriv ℝ i g (u z)‖ ≤ B) →
      eLpNormWkp p U 1 (fun z => g (u z)) ≤ C * (1 + eLpNormWkp p S 1 u) := by
  set A : ℝ≥0∞ := volume (closure U) ^ (p : ℝ≥0∞).toReal⁻¹
  have hA : A ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hU.measure_lt_top.ne
  refine ⟨B * A.toNNReal + (B + 1), fun g W u hW hg huc huW hB => ?_⟩
  set X := eLpNormWkp p S 1 u
  have hY : eLpNormWkp p (closure U) 1 u ≤ X := eLpNormWkp_mono_set hUS
  calc
    _ ≤ eLpNormWkp p (closure U) 1 (fun z => g (u z)) := eLpNormWkp_mono_set subset_closure
    _ ≤ B * A + ↑(B + 1) * eLpNormWkp p (closure U) 1 u :=
      eLpNormWkp_one_comp_le isClosed_closure.measurableSet (fun h => absurd h (by positivity))
        (huc.mono hUS) hW hg (huW.mono_left hUS) (fun z hz => ?_) fun z hz => ?_
    _ ≤ B * A * (1 + X) + ↑(B + 1) * (1 + X) :=
      add_le_add (le_mul_of_one_le_right' le_self_add)
        (mul_le_mul' le_rfl (hY.trans le_add_self))
    _ = ↑(B * A.toNNReal + (B + 1)) * (1 + X) := by
      push_cast
      rw [ENNReal.coe_toNNReal hA]
      ring
  · rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hB z (hUS hz) 0 zero_le_one
  · rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one, NNReal.coe_add]
    exact (hB z (hUS hz) 1 le_rfl).trans (by simp)

/-- The uniform half-plane composition bound for codomains in a larger universe.
This permits induction with the derivative as the outer map. -/
private theorem exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane_aux (hp : 2 < p)
    (k : ℕ) (B : ℝ≥0) {G : Type (max uF uG)}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U : Set ℂ} (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ (g : F → G) (W : Set F) (u : ℂ → F), IsOpen W → ContDiffOn ℝ (k + 1) g W →
      ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) → MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) W →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i g (u z)‖ ≤ B) →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) ^ (k + 1) := by
  induction k generalizing G U with
  | zero =>
    have hUc : IsCompact (closure (U ∩ {z | 0 ≤ z.im})) :=
      hU.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    obtain ⟨C, hC⟩ := exists_eLpNormWkp_one_comp_le_one_add_of_norm_le_on_set 
      (F := F) (G := G) (p := p) B hUc (closure_inter_setOf_im_nonneg_subset hUΩ)
    refine ⟨C, fun g W u hW hg huc huW hB => ?_⟩
    simpa using hC g W u hW (by simpa using hg) huc huW hB
  | succ k ih =>
    obtain ⟨V, hUV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hU hUΩ
    -- The bound for `g` itself controls the `Lᵖ` part, the bound for `Dg` on `V` and the product
    -- bound for `(A, T) ↦ A ∘L T` control the weak derivative `Dg(u) ∘ Du`.
    obtain ⟨C₀, hC₀⟩ := ih (G := G) hU hUΩ
    obtain ⟨C₁, hC₁⟩ := ih (G := F →L[ℝ] G) hVc hVΩ
    obtain ⟨Cc, hCc⟩ := exists_eLpNormWkp_succ_compL_le_halfPlane (F := ℂ) (G := F)
      (H := G) (Ω := V) hp (one_lt_two.trans hp) le_rfl k hU hUV
    refine ⟨_, fun g W u hW hg huc huW hB => eLpNormWkp_succ_succ_comp_le_of_le hW hg subset_rfl
      (inter_setOf_im_nonneg_ae_eq_interior Ω)
      (inter_subset_inter_left _ (subset_closure.trans hUΩ))
      (inter_subset_inter_left _ (subset_closure.trans hVΩ)) huc huW
      (hC₀ g W u hW (hg.of_le (by norm_cast; omega)) huc huW
        fun z hz i hi => hB z hz i (by omega))
      (hC₁ (fderiv ℝ g) W u hW (hg.fderiv_of_isOpen hW (by push_cast; rfl)) huc huW
        fun z hz i hi => by rw [norm_iteratedFDeriv_fderiv]; exact hB z hz (i + 1) (by omega))
      hCc⟩

variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Local bound for composition, uniform in the map.** Let `p > 2`, let `U` have compact closure
contained in `Ω` and let `B ≥ 0`. There is a constant `C` such that
`‖g ∘ u‖_{W^{k+1,p}(U⁺)} ≤ C (1 + ‖u‖_{W^{k+1,p}(Ω⁺)})^{k+1}` for every map `g : F → G` that is
`C^{k+1}` on an open set `W` and every `u` continuous on `Ω⁺` with `u(Ω⁺) ⊆ W`, provided the
derivatives of `g` of orders `0` through `k + 1` have norm at most `B` on `u(Ω⁺)`. The constant
depends on `g` only through `B`, which makes the bound uniform along a sequence of maps with
uniformly bounded derivatives. -/
theorem exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane
    (hp : 2 < p) (k : ℕ) (B : ℝ≥0) {U : Set ℂ}
    (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ (g : F → G) (W : Set F) (u : ℂ → F), IsOpen W → ContDiffOn ℝ (k + 1) g W →
      ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) → MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) W →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i g (u z)‖ ≤ B) →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) ^ (k + 1) := by
  -- Move the values to `ULift G`, which lies in a universe at least that of `F`.
  let e : G ≃ₗᵢ[ℝ] ULift.{uF} G := (LinearIsometryEquiv.ulift ℝ G).symm
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane_aux.{uF, uG} (F := F)
    (G := ULift.{uF} G) hp k B hU hUΩ
  refine ⟨C, fun g W u hW hg huc huW hB => ?_⟩
  rw [← eLpNormWkp_linearIsometryEquiv_comp e]
  refine hC (fun x => e (g x)) W u hW (e.toContinuousLinearEquiv.contDiff.comp_contDiffOn hg) huc
    huW fun z hz i hi => ?_
  rw [← Function.comp_def e g, e.norm_iteratedFDeriv_comp_left]
  exact hB z hz i hi

end TauCeti
