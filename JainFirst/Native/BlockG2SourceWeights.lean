module

public import JainFirst.Native.BlockG2NeckWeights
import all JainFirst.Native.BlockG2NeckWeights

/-!
# Comparison with the piecewise source neck weight

Schmäschke, arXiv:1606.05327v1, Lemma 7.13 (PDF pages 87–90), uses a neck
weight with exponent `| |s| - R |`, writing `2R` for the actual half-length.
The smooth exponent used in `BlockG2NeckWeights` differs from that exponent
by at most two. Thus its raw jets have a uniform two-sided comparison with
the piecewise weighted jets, with constant `exp (2δ)`. This concerns norms;
it does not import the source's analytic recovery theorem.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false

/-- The piecewise exponent of the source neck norm, using actual half-length `R`. -/
@[expose] def sourceNeckExponent (R s : ℝ) : ℝ := abs (|s| - R)

/-- Rounding changes the actual source neck exponent by at most two, uniformly in `R`. -/
theorem movingNeckExponent_sub_source_le (R s : ℝ) :
    |movingNeckExponent R s - sourceNeckExponent R s| ≤ 2 := by
  have h₀ : abs (neckRadius s - |s|) ≤ 1 := abs_le.mpr
    ⟨by linarith [(neckRadius_bounds s).1], by linarith [(neckRadius_bounds s).2]⟩
  have h₁ : abs (abs (neckRadius s - R) - abs (|s| - R)) ≤ 1 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa only [sub_sub_sub_cancel_right] using h₀)
  have h₂ : abs (neckRadius (neckRadius s - R) - abs (neckRadius s - R)) ≤ 1 := abs_le.mpr
    ⟨by linarith [(neckRadius_bounds (neckRadius s - R)).1],
      by linarith [(neckRadius_bounds (neckRadius s - R)).2]⟩
  change abs (neckRadius (neckRadius s - R) - abs (|s| - R)) ≤ 2
  calc
    _ ≤ abs (neckRadius (neckRadius s - R) - abs (neckRadius s - R)) +
        abs (abs (neckRadius s - R) - abs (|s| - R)) := abs_sub_le _ _ _
    _ ≤ 2 := by linarith

/-- The rounded source weight is at most `exp (2δ)` times the actual source weight. -/
theorem movingNeckWeight_le (δ R s : ℝ) (hδ : 0 ≤ δ) :
    Real.exp (δ * movingNeckExponent R s) ≤
      Real.exp (2 * δ) * Real.exp (δ * sourceNeckExponent R s) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (movingNeckExponent_sub_source_le R s)).2
  nlinarith

/-- The reverse comparison has the same neck-independent constant. -/
theorem sourceNeckWeight_le (δ R s : ℝ) (hδ : 0 ≤ δ) :
    Real.exp (δ * sourceNeckExponent R s) ≤
      Real.exp (2 * δ) * Real.exp (δ * movingNeckExponent R s) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (movingNeckExponent_sub_source_le R s)).1
  nlinarith

/-- The raw weighted jets satisfy exactly V2's uniform comparison, for every neck
length and source coordinate. The comparison changes no jet or boundary condition. -/
theorem sourceNeckJet_uniformNormComparison (δ : ℝ) (hδ : 0 ≤ δ) :
    NativeInterface.V2.UniformNormComparison (W := BlockJet) (univ : Set (ℝ × ℝ))
      (fun a x ↦ ‖Real.exp (δ * sourceNeckExponent a.1 a.2) • x‖)
      (fun a x ↦ ‖Real.exp (δ * movingNeckExponent a.1 a.2) • x‖) := by
  refine ⟨Real.exp (2 * δ), Real.exp_pos _, fun a _ x ↦ ?_⟩
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  constructor
  · exact (mul_le_mul_of_nonneg_right (sourceNeckWeight_le δ a.1 a.2 hδ)
      (norm_nonneg x)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (movingNeckWeight_le δ a.1 a.2 hδ)
      (norm_nonneg x)).trans_eq (by ring)

/-- At the thick-component centre the original growing and source weights are not
uniformly comparable by the identity. This is an explicit norm-coordinate obstruction,
not a claim about nonexistence of geometric strip gluing. -/
theorem not_identity_sourceGrowing_uniformNormComparison (δ : ℝ) (hδ : 0 < δ) :
    ¬ NativeInterface.V2.UniformNormComparison (W := ℝ) (Ici (0 : ℝ))
      (fun R x ↦ ‖Real.exp (δ * |R|) • x‖)
      (fun R x ↦ ‖Real.exp (δ * sourceNeckExponent R R) • x‖) := by
  rintro ⟨C, hC, hbound⟩
  let R := (|Real.log C| + 1) / δ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h := (hbound R hR (1 : ℝ)).1
  have he : Real.exp (δ * R) ≤ C := by
    simpa only [sourceNeckExponent, abs_of_nonneg hR, sub_self, abs_zero,
      mul_zero, Real.exp_zero, one_smul, norm_one, mul_one, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  have hlog := Real.log_le_log (Real.exp_pos (δ * R)) he
  rw [Real.log_exp] at hlog
  have hprod : δ * R = |Real.log C| + 1 := by
    dsimp [R]
    field_simp [hδ.ne']
  rw [hprod] at hlog
  linarith [le_abs_self (Real.log C)]

end JainFirst.Native.BlockG2
