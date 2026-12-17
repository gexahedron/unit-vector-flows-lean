module

public import JainFirst.Floer.V4.PairExistence.ChordWindowEnergy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative value and gradient decay on a straightened strip end

Uniform second derivatives make the first-derivative field Lipschitz on
fixed windows. Its local square integral is controlled by the tail area.
A transverse slice inequality then bounds the values at the same rate.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff NNReal Topology

set_option maxHeartbeats 1000000

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T

/-- Exponential area decay gives pointwise value and gradient decay on a
straightened end once its first derivative and its derivative are uniformly bounded.
The conclusion uses the whole closed strip for the within derivatives. -/
theorem exists_stripEnd_C1_of_area_exp_and_uniform_second
    {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁)
    {a B : ℝ} {M : ℝ≥0} (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T))
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (hD : ∀ z ∈ Ici a ×ˢ T, ‖fderivWithin ℝ u (Ici a ×ˢ T) z‖ ≤ B)
    (hD₂ : ∀ z ∈ Ici a ×ˢ T,
      ‖fderivWithin ℝ (fderivWithin ℝ u (Ici a ×ˢ T)) (Ici a ×ˢ T) z‖₊ ≤ M)
    {e : ℝ × ℝ → ℝ} {c A α : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (he : IntegrableOn e (Ici a ×ˢ T))
    (hcoe : ∀ z ∈ Ici a ×ˢ T, c * ‖fderivWithin ℝ u (Ici a ×ˢ T) z‖ ^ 2 ≤ e z)
    (henergy : ∀ s ≥ a, (∫ z in Ici s ×ˢ T, e z) ≤ A * Real.exp (-α * s)) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖u (s, t)‖ + ‖fderivWithin ℝ u S (s, t)‖ ≤ C * Real.exp (-(α / 4) * s) := by
  let Q := Ici a ×ˢ T
  let Du := fderivWithin ℝ u Q
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ici a).prod (uniqueDiffOn_Icc zero_lt_one)
  have hd : ContDiffOn ℝ 1 Du Q := hu.fderivWithin hQ (by norm_num)
  have he₀ (z : ℝ × ℝ) (hz : z ∈ Q) : 0 ≤ e z :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hcoe z hz)
  have hlp : ∀ᶠ s : ℝ in atTop,
      (∀ t ∈ T, ‖Du (s, t)‖ ≤ B) ∧
      LipschitzOnWith M Du (Icc s (s + 1) ×ˢ T) ∧
      IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (Icc s (s + 1) ×ˢ T) ∧
      (∫ z in Icc s (s + 1) ×ˢ T, ‖Du z‖ ^ 2) ≤ (A / c) * Real.exp (-α * s) := by
    filter_upwards [eventually_ge_atTop a] with s hs
    let W := Icc s (s + 1) ×ˢ T
    have hWQ : W ⊆ Q := fun _ hz ↦ ⟨hs.trans hz.1.1, hz.2⟩
    have hWc : IsCompact W := isCompact_Icc.prod isCompact_Icc
    have hWu : UniqueDiffOn ℝ W :=
      (uniqueDiffOn_Icc (lt_add_one s)).prod (uniqueDiffOn_Icc zero_lt_one)
    refine ⟨fun t ht ↦ hD _ ⟨hs, ht⟩, ?_, ?_⟩
    · apply Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le
        ((hd.differentiableOn one_ne_zero).mono hWQ) _
        ((convex_Icc _ _).prod (convex_Icc _ _))
      intro z hz
      have hh := ((hd.differentiableOn one_ne_zero z (hWQ hz)).hasFDerivWithinAt.mono hWQ
        ).fderivWithin (hWu z hz)
      rw [hh]
      exact hD₂ z (hWQ hz)
    · have hi : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) W :=
        (hd.continuousOn.norm.pow 2 |>.mono hWQ).integrableOn_compact hWc
      refine ⟨hi, ?_⟩
      have hlo : c * (∫ z in W, ‖Du z‖ ^ 2) ≤ ∫ z in W, e z := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hi.const_mul _) (he.mono_set hWQ) hWc.measurableSet
          (fun z hz ↦ hcoe z (hWQ hz))
      have hsQ : Ici s ×ˢ T ⊆ Q := fun _ hz ↦ ⟨hs.trans hz.1, hz.2⟩
      have hhi : (∫ z in W, e z) ≤ ∫ z in Ici s ×ˢ T, e z :=
        setIntegral_mono_set (he.mono_set hsQ)
          (ae_restrict_of_forall_mem (measurableSet_Ici.prod measurableSet_Icc)
            (fun z hz ↦ he₀ z (hsQ hz)))
          (Filter.Eventually.of_forall (fun _ hz ↦ ⟨hz.1.1, hz.2⟩))
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).2
      rw [mul_comm]
      exact hlo.trans (hhi.trans (henergy s hs))
  obtain ⟨C, hC, hC'⟩ := stripWindow_eventually_norm_le_exp_of_integral_sq
    (f := Du) (div_nonneg hA hc.le) hlp
  apply exists_stripEnd_value_add_deriv_le_exp hC hL (hu.of_le (by simp)) hu₀ hu₁
  filter_upwards [hC', eventually_gt_atTop a] with s hs hsa
  intro t ht
  have hset : Q = S ∩ Prod.fst ⁻¹' Ici a := by
    ext z
    exact ⟨fun hz ↦ ⟨⟨mem_univ _, hz.2⟩, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1.2⟩⟩
  have hEq : Du (s, t) = fderivWithin ℝ u S (s, t) := by
    unfold Du
    rw [hset, fderivWithin_inter
      (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds hsa))]
  rw [← hEq]
  exact hs t ht

end JainFirst.Floer.V4
