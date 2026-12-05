module

public import JainFirst.Pairwise.NativeSelectedStageChainClass
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge

/-!
# Cancellation of the actual chordwise modal corrections

The floor counts and prescribed end angles in the weighted strip index formula
are both functions of the full original chord. Exact matching therefore cancels
them along the retained chain. This file records only the scalar algebra; the
actual operator formula and geometric closed Maslov evaluation are constructed
in their separate native modules.
-/

public noncomputable section

open scoped BigOperators

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Every genuine additive endpoint correction cancels along a matched finite
chain with its original exterior endpoints. -/
theorem indexAngle_defect_of_matched_endCorrections {C : Type} {N : ℕ}
    {input output : C} (inputs outputs : Fin (N + 1) → C)
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (τ : ℝ) (index : ℤ) (indices : Fin (N + 1) → ℤ)
    (angle : ℝ) (angles : Fin (N + 1) → ℝ) (correction : C → ℝ)
    (hIndex : (index : ℝ) * τ = angle + correction output - correction input)
    (hIndices : ∀ i, (indices i : ℝ) * τ =
      angles i + correction (outputs i) - correction (inputs i)) :
    (((index - ∑ i, indices i : ℤ) : ℝ) * τ) = angle - ∑ i, angles i := by
  have hTel := NativeSelectedStageChain.sum_endpoint_differences
    (fun i ↦ correction (inputs i)) (fun i ↦ correction (outputs i))
    (fun i ↦ congrArg correction (hMatch i))
  rw [hIn, ← hOut] at hTel
  have hSum : (∑ i, (indices i : ℝ) * τ) =
      ∑ i, (angles i - (correction (inputs i) - correction (outputs i))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hIndices]
    ring
  rw [Finset.sum_sub_distrib, hTel] at hSum
  push_cast
  rw [sub_mul, Finset.sum_mul, hIndex, hSum]
  ring

/-- The prescribed weighted modal count and determinant end angle form one
literal scalar correction per original chord. -/
def chordCorrection {C : Type} {n : ℕ} (q : C → Fin n → ℝ) (x : C) : ℝ :=
  ((∑ j, ⌊-q x j / Real.pi⌋ : ℤ) : ℝ) * (2 * Real.pi) + 2 * ∑ j, q x j

/-- The absolute prescribed-angle index formula has precisely output-minus-input
endpoint correction, in the orientation of the native strip class. -/
theorem prescribedIndexAngle_eq_correction {C : Type} {n : ℕ}
    (q : C → Fin n → ℝ) (input output : C) (index : ℤ) (angle : ℝ)
    (hIndex : (index : ℝ) * (2 * Real.pi) =
      ((∑ j, (⌊-q output j / Real.pi⌋ - ⌊-q input j / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
        angle - 2 * (∑ j, q input j) + 2 * ∑ j, q output j) :
    (index : ℝ) * (2 * Real.pi) = angle + chordCorrection q output - chordCorrection q input := by
  rw [hIndex, Finset.sum_sub_distrib, Int.cast_sub]
  dsimp only [chordCorrection]
  ring

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
