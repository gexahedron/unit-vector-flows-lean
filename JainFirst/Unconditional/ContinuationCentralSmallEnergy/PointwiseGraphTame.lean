module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphAbsorption
public import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Topology.Algebra.Module.BilinearForm

/-! A pointwise choice of base area from vertical tameness. Compactness
and openness will give one choice for the original confined graph. -/

@[expose] public noncomputable section

open Set

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_base_area_tames_triangular
    (J : ((ℝ × ℝ) × V) →L[ℝ] ((ℝ × ℝ) × V)) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (horiz : ∀ p, (J p).1 = (-p.1.2, p.1.1))
    (hVert : ∀ v ≠ 0, 0 < B v (J (0,v)).2) :
    ∃ C > 0, ∀ p : (ℝ × ℝ) × V, p ≠ 0 →
      0 < C * (p.1.1 * (J p).1.2 - p.1.2 * (J p).1.1) + B p.2 (J p).2 := by
  let VJ : V →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) V).comp
      (J.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V))
  have hv : ∀ v ≠ 0, 0 < B v (VJ v) := hVert
  obtain ⟨μ, hμ, hcoef⟩ := (isCompact_singleton (x := VJ)).exists_pos_forall_mul_norm_sq_le_compRight B
    (by simpa using hv)
  let b := ‖B‖ * ‖J‖
  have hMix : ∀ (a : ℝ × ℝ) v, -(b * ‖a‖ * ‖v‖) ≤ B v (J (a,0)).2 := by
    intro a v
    have h0 : ‖(J (a,(0 : V))).2‖ ≤ ‖J (a,(0 : V))‖ := le_max_right _ _
    have h := h0.trans (J.le_opNorm (a,0))
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
    have hBV := B.le_opNorm₂ v (J (a,(0 : V))).2
    have hh : ‖B v (J (a,(0 : V))).2‖ ≤ b * ‖a‖ * ‖v‖ := by
      refine hBV.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖B‖ * ‖v‖)).trans_eq ?_)
      dsimp [b]
      ring
    exact (neg_le_neg hh).trans (neg_abs_le _)
  let C := b ^ 2 / (2 * μ) + 1
  refine ⟨C, by dsimp [C]; positivity, fun p hp ↦ ?_⟩
  have h := triangular_graph_pairing_positive J.toLinearMap B.toBilinForm horiz hμ
    (le_rfl : b ^ 2 / (2 * μ) + 1 ≤ C) (hcoef VJ (mem_singleton _)) hMix p
  refine lt_of_lt_of_le ?_ h
  by_cases h0 : p.1 = 0
  · have h1 : p.2 ≠ 0 := fun h1 ↦ hp (Prod.ext h0 h1)
    have hn : 0 < ‖p.2‖ := norm_pos_iff.mpr h1
    positivity
  · have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr h0
    positivity

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_base_area_tames_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_base_area_tames_triangular
