module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import JainFirst.Graph

/-!
# Index arithmetic of the capping route (package C3, step 5; no analysis)

* `fixedIndex_parity_of_capping`: if the fixed index `ind D₀` and the cap indices satisfy the
  excision identity `ind D₀ + Σ ind C_in + ind C_out = r + μ`, the input caps have parity `deg`,
  the output cap parity `deg + r`, and `μ` is even, then `ind D₀ ≡ Σ deg_in − deg_out` (the
  `CentreParity` right-hand side; no `n − 2` shift).
* `fixedIndex_parity_of_capping_shift`: the same with a universal cap constant `κ` added to every
  cap (`ind C_in ≡ deg + κ`, `ind C_out ≡ deg + r + κ`): the error is `(m + 1) κ` for `m` inputs.
  So a wrong universal constant would falsify the parity at even arity `m` (triangles).
* `card_dart_even`: the complex rank `r = |Dart E|` is even, so a constant of the form `r · c` is
  zero mod 2 (this is how step 3 avoids an absolute scalar cap computation).
-/

@[expose] public section

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Capping

/-- **The capping index arithmetic.** -/
theorem fixedIndex_parity_of_capping {ι : Type*} [Fintype ι] (indD : ℤ) (capIn : ι → ℤ)
    (capOut r μ : ℤ) (degIn : ι → ZMod 2) (degOut : ZMod 2)
    (hsum : indD + ∑ i, capIn i + capOut = r + μ)
    (hin : ∀ i, (capIn i : ZMod 2) = degIn i) (hout : (capOut : ZMod 2) = degOut + r)
    (hμ : Even μ) :
    (indD : ZMod 2) = (∑ i, degIn i) - degOut := by
  have h := congrArg (fun k : ℤ ↦ (k : ZMod 2)) hsum
  push_cast at h
  obtain ⟨k, hk⟩ := hμ
  have hμ2 : (μ : ZMod 2) = 0 := by
    rw [hk]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  simp only [hin, hout, hμ2, add_zero] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h - (∑ i, degIn i) * h2

/-- **The capping arithmetic with a universal cap constant `κ`**: the parity is off by
`(card ι + 1) κ`. -/
theorem fixedIndex_parity_of_capping_shift {ι : Type*} [Fintype ι] (indD : ℤ) (capIn : ι → ℤ)
    (capOut r μ : ℤ) (degIn : ι → ZMod 2) (degOut κ : ZMod 2)
    (hsum : indD + ∑ i, capIn i + capOut = r + μ)
    (hin : ∀ i, (capIn i : ZMod 2) = degIn i + κ) (hout : (capOut : ZMod 2) = degOut + r + κ)
    (hμ : Even μ) :
    (indD : ZMod 2) = (∑ i, degIn i) - degOut + ((Fintype.card ι : ZMod 2) + 1) * κ := by
  have h := congrArg (fun k : ℤ ↦ (k : ZMod 2)) hsum
  push_cast at h
  obtain ⟨k, hk⟩ := hμ
  have hμ2 : (μ : ZMod 2) = 0 := by
    rw [hk]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  simp only [hin, hout, hμ2, add_zero, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h - ((∑ i, degIn i) + (Fintype.card ι : ZMod 2) * κ + κ) * h2

/-- The complex rank of the selected fibre, `|Dart E| = 2 |E|`, is even. -/
theorem card_dart_even (E : Type*) [Fintype E] : Even (Fintype.card (Dart E)) := by
  refine ⟨Fintype.card E, ?_⟩
  rw [Fintype.card_prod, Fintype.card_bool]
  ring

/-- A universal constant of the form `r · c` vanishes mod 2 for the selected rank. -/
theorem card_dart_mul_eq_zero (E : Type*) [Fintype E] (c : ZMod 2) :
    (Fintype.card (Dart E) : ZMod 2) * c = 0 := by
  obtain ⟨k, hk⟩ := card_dart_even E
  rw [hk]
  push_cast
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul]

end JainFirst.Unconditional.Polygon.Capping
