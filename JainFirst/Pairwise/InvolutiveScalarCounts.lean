module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Scalar transport on a free involution

Over a characteristic-two domain, a unit-valued weight transported by one
fixed scalar under an involution is invariant. Thus an endpoint-dependent
scalar is harmless on a finite strip fibre preserved by reversal.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Pairwise.InvolutiveScalarCounts

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

/-- A characteristic-two domain has no nontrivial square root of one. -/
theorem eq_one_of_mul_self_eq_one (c : R) (h : c * c = 1) : c = 1 := by
  have hz : (c - 1) * (c - 1) = 0 := by
    calc
      _ = c * c - (c + c) + 1 := by ring
      _ = 0 := by rw [h, CharTwo.add_self_eq_zero]; simp [CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

variable {ι : Type*}

/-- Applying scalar transport twice proves invariance on each element.
No nonemptiness assumption on the entire carrier is necessary. -/
theorem weight_invariant (r : ι → ι) (hr : Function.Involutive r)
    (w : ι → R) (hw : ∀ i, w i ≠ 0) (c : R)
    (htransport : ∀ i, w (r i) = c * w i) : ∀ i, w (r i) = w i := by
  intro i
  have hcycle : c * c * w i = w i := by
    rw [mul_assoc, ← htransport i, ← htransport (r i), hr i]
  have hc : c * c = 1 := mul_right_cancel₀ (hw i) (by simpa using hcycle)
  rw [htransport i, eq_one_of_mul_self_eq_one c hc, one_mul]

/-- Pair cancellation for a finite support, allowing any scalar in the
transport identity and requiring only nonzero weights on that support. -/
theorem sum_eq_zero_of_scalar_involution (s : Finset ι) (r : ι → ι)
    (w : ι → R) (c : R)
    (hmem : ∀ i ∈ s, r i ∈ s) (hr : ∀ i ∈ s, r (r i) = i)
    (hfree : ∀ i ∈ s, r i ≠ i) (hw : ∀ i ∈ s, w i ≠ 0)
    (htransport : ∀ i ∈ s, w (r i) = c * w i) :
    ∑ i ∈ s, w i = 0 := by
  apply Finset.sum_involution (fun i _ ↦ r i)
  · intro i hi
    have hcycle : c * c * w i = w i := by
      rw [mul_assoc, ← htransport i hi, ← htransport (r i) (hmem i hi), hr i hi]
    have hc : c * c = 1 := mul_right_cancel₀ (hw i hi) (by simpa using hcycle)
    rw [htransport i hi, eq_one_of_mul_self_eq_one c hc, one_mul]
    exact CharTwo.add_self_eq_zero _
  · intro i hi _
    exact hfree i hi
  · exact hmem
  · exact hr

/-- The complete finite fibre version, including the empty fibre. -/
theorem count_eq_zero_of_scalar_involution [Fintype ι] (r : ι → ι)
    (hr : Function.Involutive r) (hfree : ∀ i, r i ≠ i)
    (w : ι → Rˣ) (c : R)
    (htransport : ∀ i, (w (r i) : R) = c * (w i : R)) :
    ∑ i, (w i : R) = 0 :=
  sum_eq_zero_of_scalar_involution Finset.univ r (fun i ↦ (w i : R)) c
    (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ hr i) (fun i _ ↦ hfree i)
    (fun i _ ↦ (w i).ne_zero) (fun i _ ↦ htransport i)

end JainFirst.Pairwise.InvolutiveScalarCounts
