module

public import JainFirst.Pairwise.FiniteWeightedBoundary

/-! Read a rectangular count in the two endpoint gauges, without changing
the actual fibre or either enumeration. The input index is the column.
For the incoming first torus the member is RU, the return direction of
paper row 2 at the original parameter b 0. Its source is the ordinary
torus (inverse normalization g), its target the full incoming chords
(positive gauge m). The two endpoint comparisons are explicit inputs. -/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.FiniteWeightedBoundary

set_option autoImplicit false
set_option Elab.async false

variable {X Y K : Type*} [Field K]

/-- Conjugating the actual sum is the same as inserting the two gauges
on each of its original summands, including for an empty fibre. -/
theorem endpoint_gauged_count_entry
    (F : X → Y → Type*) [∀ x y, Fintype (F x y)]
    (w : ∀ x y, F x y → Kˣ) (g : X → Kˣ) (m : Y → Kˣ)
    (x : X) (y : Y) :
    (m y : K) * countMatrix F (fun i o z ↦ (w i o z : K)) y x * ((g x)⁻¹ : Kˣ).val =
      countMatrix F (fun i o z ↦ ((m o * w i o z * (g i)⁻¹ : Kˣ) : K)) y x := by
  simp only [countMatrix, Finset.mul_sum, Finset.sum_mul, Units.val_mul]

/-- A chain equation on the raw operators gives the displayed matrix
identity for the same weighted rectangular count. No assumption on its
displayed entries or on a weighted boundary sum is required. -/
theorem endpoint_gauged_count_chain [Fintype X] [Fintype Y]
    (F : X → Y → Type*) [∀ x y, Fintype (F x y)]
    (w : ∀ x y, F x y → Kˣ) (g : X → Kˣ) (m : Y → Kˣ)
    (A d : Matrix X X K) (B Q : Matrix Y Y K)
    (hd : ∀ x y, (g y : K) * A y x * ((g x)⁻¹ : Kˣ).val = d y x)
    (hQ : ∀ x y, (m y : K) * B y x * ((m x)⁻¹ : Kˣ).val = Q y x)
    (h : ∀ v : X → K,
      (countMatrix F (fun i o z ↦ (w i o z : K))).mulVecLin (A.mulVecLin v) =
        B.mulVecLin ((countMatrix F (fun i o z ↦ (w i o z : K))).mulVecLin v)) :
    let I := countMatrix F (fun i o z ↦ ((m o * w i o z * (g i)⁻¹ : Kˣ) : K))
    I * d = Q * I := by
  intro I
  let C := countMatrix F (fun i o z ↦ (w i o z : K))
  have hC (x : X) (y : Y) : (m y : K) * C y x * ((g x)⁻¹ : Kˣ).val = I y x :=
    endpoint_gauged_count_entry F w g m x y
  have hraw : C * A = B * C := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h v
  ext y x
  calc
    (I * d) y x = (m y : K) * (C * A) y x * ((g x)⁻¹ : Kˣ).val := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [← hC z y, ← hd x z]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = (m y : K) * (B * C) y x * ((g x)⁻¹ : Kˣ).val := by rw [hraw]
    _ = (Q * I) y x := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [← hQ z y, ← hC x z]
      simp only [mul_assoc, Units.inv_mul_cancel_left]

end JainFirst.Pairwise.FiniteWeightedBoundary

/-- info: 'JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_entry

/-- info: 'JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_chain
