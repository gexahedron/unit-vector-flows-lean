module

public import JainFirst.Validation.OriginalCompactRectangularGauge

/-! The two incidence-test orders compare counts in the ordinary chord
gauge. Keep both original fibres and both enumerations, with the source
as column. In either product the intermediate chord's two factors cancel;
the same two outer factors multiply the entire error, including any
cancellation between the two summands. -/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.FiniteWeightedBoundary

set_option autoImplicit false
set_option Elab.async false

/-- Normalize the differential and homotopy counts on the same chords.
Each weight is changed on the original element of its dependent fibre. -/
theorem endpoint_gauged_count_error_entry
    {X K : Type*} [Field K] [Fintype X]
    (D : X → X → Type*) (H : X → X → Type*)
    [∀ i o, Fintype (D i o)] [∀ i o, Fintype (H i o)]
    (wD : ∀ i o, D i o → Kˣ) (wH : ∀ i o, H i o → Kˣ)
    (g : X → Kˣ) (x y : X) :
    let A := countMatrix D (fun i o z ↦ (wD i o z : K))
    let N := countMatrix H (fun i o z ↦ (wH i o z : K))
    let d := countMatrix D (fun i o z ↦ ((g o * wD i o z * (g i)⁻¹ : Kˣ) : K))
    let h := countMatrix H (fun i o z ↦ ((g o * wH i o z * (g i)⁻¹ : Kˣ) : K))
    (d * h + h * d) y x = (g y : K) * (A * N + N * A) y x * ((g x)⁻¹ : Kˣ).val := by
  intro A N d h
  have hd (i o : X) : (g o : K) * A o i * ((g i)⁻¹ : Kˣ).val = d o i :=
    endpoint_gauged_count_entry D wD g g i o
  have hh (i o : X) : (g o : K) * N o i * ((g i)⁻¹ : Kˣ).val = h o i :=
    endpoint_gauged_count_entry H wH g g i o
  have hdh : (d * h) y x = (g y : K) * (A * N) y x * ((g x)⁻¹ : Kˣ).val := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [← hd z y, ← hh x z]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hhd : (h * d) y x = (g y : K) * (N * A) y x * ((g x)⁻¹ : Kˣ).val := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [← hh z y, ← hd x z]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [Matrix.add_apply, Matrix.add_apply, mul_add, add_mul, hdh, hhd]

end JainFirst.Pairwise.FiniteWeightedBoundary

/-- info: 'JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_error_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.FiniteWeightedBoundary.endpoint_gauged_count_error_entry
