module

public import JainFirst.Native.StripAnalysis.StripEdgeGauge
import Mathlib.Analysis.Calculus.MeanValue
import all JainFirst.Floer.Strip

/-!
# Uniform decay of the actual strip gauge

The derivative bound for a strip field and its value on one horizontal edge
control its values on the entire strip. Applied to the constructed freezing
gauge, this retains its convergence to the identity uniformly in the transverse
coordinate. No further choice of gauge is needed.
-/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound for the actual derivative controls the change from the lower edge
to any point of the same vertical segment. -/
theorem norm_stripField_sub_lowerEdge_le
    (A : ℝ × ℝ → E) (hA : Differentiable ℝ A) (s : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ A (s, t)‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖A (s, t) - A (s, 0)‖ ≤ B := by
  have hd (r : ℝ) : HasDerivAt (fun q : ℝ ↦ A (s, q))
      (fderiv ℝ A (s, r) (0, 1)) r :=
    (hA (s, r)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))
  have hb (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖fderiv ℝ A (s, r) (0, 1)‖ ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ A (s, r)‖ * ‖((0, 1) : ℝ × ℝ)‖ :=
        (fderiv ℝ A (s, r)).le_opNorm _
      _ = ‖fderiv ℝ A (s, r)‖ := by simp
      _ ≤ B := hD r (Ico_subset_Icc_self hr)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r (_ : r ∈ Icc (0 : ℝ) 1) ↦ (hd r).hasDerivWithinAt) hb t ht
  exact h.trans (by simpa only [sub_zero] using mul_le_of_le_one_right hB ht.2)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The existing gauge construction also gives uniform value decay on the
whole closed strip. Its operator and inverse estimates are retained. -/
theorem exists_stripEdgeGauge_with_valueDecay
    (C : Bool → ℝ → V →L[ℝ] V) (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M)
    (hTail : ∀ b s, ‖C b s‖ + ‖deriv (C b) s‖ ≤ M * Real.exp (-κ * |s|))
    (J : V →L[ℝ] V) (hJ : ∀ b s v, C b s (J v) = J (C b s v)) :
    ∃ (A : ℝ × ℝ → V →L[ℝ] V) (N : ℝ), 0 ≤ N ∧ ContDiff ℝ ∞ A ∧
      (∀ z, (A z).IsInvertible) ∧ ContDiff ℝ ∞ (fun z ↦ (A z).inverse) ∧
      (∀ z v, A z (J v) = J (A z v)) ∧
      (∀ (b : Bool) s, A (s, if b then 1 else 0) = 1 + C b s) ∧
      (∀ z ∈ Floer.closedStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ N ∧
        ‖(A z).inverse‖ + ‖fderiv ℝ (fun x ↦ (A x).inverse) z‖ ≤ N ∧
        ‖fderiv ℝ A z‖ ≤ N * Real.exp (-κ * |z.1|)) ∧
      ∀ z ∈ Floer.closedStrip, ‖A z - 1‖ ≤ (M + N) * Real.exp (-κ * |z.1|) := by
  obtain ⟨A, N, hN, hA, hInv, hB, hAJ, hEdge, hJet⟩ :=
    exists_stripEdgeGauge C hC hSmall hκ hM hTail J hJ
  refine ⟨A, N, hN, hA, hInv, hB, hAJ, hEdge, hJet, fun z hz ↦ ?_⟩
  have hLow : ‖A (z.1, 0) - 1‖ ≤ M * Real.exp (-κ * |z.1|) := by
    have hE : A (z.1, 0) = 1 + C false z.1 := by simpa using hEdge false z.1
    rw [hE, show 1 + C false z.1 - 1 = C false z.1 by abel]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hTail false z.1)
  have hVert := norm_stripField_sub_lowerEdge_le A (hA.differentiable (by simp)) z.1
    (B := N * Real.exp (-κ * |z.1|))
    (mul_nonneg hN (Real.exp_nonneg _)) (fun t ht ↦ (hJet (z.1, t) ht).2.2) z.2 hz
  calc
    ‖A z - 1‖ ≤ ‖A z - A (z.1, 0)‖ + ‖A (z.1, 0) - 1‖ := by
      simpa only [dist_eq_norm] using dist_triangle (A z) (A (z.1, 0)) 1
    _ ≤ N * Real.exp (-κ * |z.1|) + M * Real.exp (-κ * |z.1|) := add_le_add hVert hLow
    _ = _ := by ring

end JainFirst.Native.StripAnalysis
