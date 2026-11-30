module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# A counterexample to curved strictification with a fixed unit

We use coefficients on the basis `e = 1` of the rank-one module over `F₂[[t]]`.
The operations have coefficients `α₀ = t²`, `α₂ = 1`, `α₄ = t`, and zero otherwise.
`Stasheff` includes all nullary insertions. `Pushforward` is the full coefficient
identity `Φ̂ μ̂ = μ̂' Φ̂`, with `Φ⁰ = 0` and `Φ¹ = Id`. Its target sum uses a second
power-series variable: the coefficient of its `n`-th power in `(∑ βₖ zᵏ)^r` counts
all ordered decompositions of a word into `r` nonempty blocks, since `β₀ = 0`.

The coefficient statements suffice for rank one: every multilinear operation is
determined by its value on copies of `e`. No grading restriction on the coordinate
change is needed for the nonexistence result, which therefore also covers graded changes.
-/

public noncomputable section

open scoped BigOperators CharTwo

namespace JainFirst.CurvedStrictifyCounterexample

/-- The coefficient ring of the counterexample. -/
abbrev R := PowerSeries (ZMod 2)

private instance : CharP R 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    have h := congrArg (PowerSeries.C (R := ZMod 2))
      (CharTwo.two_eq_zero (R := ZMod 2))
    simpa only [map_ofNat, map_zero] using h)

/-- The parameter of the coefficient ring. -/
def t : R := PowerSeries.X

/-- The coefficients of the original curved operations on copies of `e`. -/
def alpha (n : ℕ) : R :=
  if n = 0 then t ^ 2 else if n = 2 then 1 else if n = 4 then t else 0

/-- The associated multilinear operations on scalar multiples of `e`. -/
def operation (n : ℕ) : (Fin n → R) →ₘₗ[R] R :=
  MultilinearMap.mkPiRing R (Fin n) (alpha n)

/-- The curved Stasheff relations in rank one, including the inner arity zero.
For an inner arity `j`, the outer arity `n - j + 1` is also the number of slots. -/
def Stasheff (a : ℕ → R) : Prop :=
  ∀ n, ∑ j ∈ Finset.range (n + 1),
    (n - j + 1) • (a (n - j + 1) * a j) = 0

private theorem weighted_alpha (n : ℕ) : n • alpha n = 0 := by
  unfold alpha
  split_ifs with h₀ h₂ h₄
  · simp [h₀]
  · simp [h₂, nsmul_eq_mul]
  · simp [h₄, nsmul_eq_mul]
  · simp

/-- All curved A∞ relations hold for the counterexample, in every arity. -/
theorem alpha_stasheff : Stasheff alpha := by
  intro n
  apply Finset.sum_eq_zero
  intro j _
  simpa only [nsmul_eq_mul, mul_assoc, zero_mul] using
    congrArg (fun x : R ↦ x * alpha j) (weighted_alpha (n - j + 1))

/-- The curvature is exactly `t² e`. -/
theorem operation_zero (x : Fin 0 → R) : operation 0 x = t ^ 2 := by
  simp [operation, alpha]

/-- The proposed unit is closed. -/
theorem operation_one_unit : operation 1 (fun _ ↦ 1) = 0 := by
  simp [operation, alpha]

/-- Both binary unit laws hold exactly on the whole rank-one module. -/
theorem binary_unit (a : R) :
    operation 2 ![1, a] = a ∧ operation 2 ![a, 1] = a := by
  simp [operation, alpha, Fin.prod_univ_two, smul_eq_mul]

/-- The fourth operation takes copies of `e` to `t e`. -/
theorem operation_four_unit : operation 4 (fun _ ↦ 1) = t := by
  simp [operation, alpha]

/-- All operations outside arities zero, two and four vanish. -/
theorem operation_eq_zero {n : ℕ} (h₀ : n ≠ 0) (h₂ : n ≠ 2) (h₄ : n ≠ 4) :
    operation n = 0 := by
  ext x
  simp [operation, alpha, h₀, h₂, h₄]

/-- The complete coefficient equation for transport by a formal coordinate change.
The left side inserts one original operation; the right side partitions all inputs.
The arity-zero equation is included, so curvature is transported exactly. -/
def Pushforward (beta a : ℕ → R) : Prop :=
  beta 0 = 0 ∧ beta 1 = 1 ∧ ∀ n,
    (∑ j ∈ Finset.range (n + 1),
      (n - j + 1) • (beta (n - j + 1) * alpha j)) =
    ∑ r ∈ Finset.range (n + 1), a r * PowerSeries.coeff n ((PowerSeries.mk beta) ^ r)

/-- Strict unitality with the fixed basis vector `e` in coefficient form.
There is no condition on curvature, which is a nullary operation. -/
def StrictUnit (a : ℕ → R) : Prop :=
  a 1 = 0 ∧ a 2 = 1 ∧ ∀ n, 3 ≤ n → a n = 0

private theorem coeff_four_square (beta : ℕ → R) (h₀ : beta 0 = 0)
    (h₁ : beta 1 = 1) :
    PowerSeries.coeff 4 ((PowerSeries.mk beta) ^ 2) = beta 2 ^ 2 := by
  simp [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, h₀, h₁,
    mul_comm, add_comm, add_left_comm]

private theorem coeff_four_cube (beta : ℕ → R) (h₀ : beta 0 = 0)
    (h₁ : beta 1 = 1) :
    PowerSeries.coeff 4 ((PowerSeries.mk beta) ^ 3) = beta 2 := by
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, h₀, h₁,
    mul_comm]

private theorem coeff_four_fourth (beta : ℕ → R) (h₀ : beta 0 = 0)
    (h₁ : beta 1 = 1) :
    PowerSeries.coeff 4 ((PowerSeries.mk beta) ^ 4) = 1 := by
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, h₀, h₁,
    mul_comm]

variable {beta a : ℕ → R}

/-- A coordinate change with identity linear term preserves the curvature exactly. -/
theorem pushforward_zero (h : Pushforward beta a) : a 0 = t ^ 2 := by
  simpa [Finset.sum_range_succ, alpha, h.2.1] using (h.2.2 0).symm

/-- Its unary operation still kills the proposed unit. -/
theorem pushforward_one (h : Pushforward beta a) : a 1 = 0 := by
  simpa [Finset.sum_range_succ, alpha, nsmul_eq_mul, h.1, h.2.1,
    PowerSeries.coeff_one_pow] using (h.2.2 1).symm

/-- The arity-two equation includes the three curvature insertion slots. -/
theorem pushforward_two (h : Pushforward beta a) : a 2 = 1 + t ^ 2 * beta 3 := by
  have hh := h.2.2 2
  simpa [Finset.sum_range_succ, alpha, nsmul_eq_mul, h.1, h.2.1,
    pushforward_one h, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    mul_comm, add_comm] using hh.symm

/-- The transported ternary coefficient vanishes without any unitality assumption. -/
theorem pushforward_three (h : Pushforward beta a) : a 3 = 0 := by
  simpa [Finset.sum_range_succ, alpha, nsmul_eq_mul, h.1, h.2.1,
    pushforward_one h, pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    mul_comm] using (h.2.2 3).symm

/-- The complete arity-four equation, before imposing the binary unit law. -/
theorem pushforward_four (h : Pushforward beta a) :
    a 4 = t + beta 3 + t ^ 2 * beta 5 + a 2 * beta 2 ^ 2 := by
  have hh := h.2.2 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hh
  simp [alpha, nsmul_eq_mul, h.2.1, pushforward_one h, pushforward_three h,
    coeff_four_square beta h.1 h.2.1, coeff_four_cube beta h.1 h.2.1,
    coeff_four_fourth beta h.1 h.2.1] at hh
  apply CharTwo.add_eq_iff_eq_add.mp
  calc
    a 4 + a 2 * beta 2 ^ 2 = a 2 * beta 2 ^ 2 + a 4 := add_comm _ _
    _ = t + beta 3 + t ^ 2 * beta 5 := hh.symm.trans (by ac_rfl)

/-- Keeping the binary unit fixed forces the cubic coordinate coefficient to vanish. -/
theorem beta_three_eq_zero (h : Pushforward beta a) (h₂ : a 2 = 1) : beta 3 = 0 := by
  have hh : t ^ 2 * beta 3 = 0 := by
    have := pushforward_two h
    rw [h₂, eq_comm, add_eq_left] at this
    exact this
  exact (PowerSeries.X_pow_mul_inj (k := 2)).mp (by simpa [t] using hh)

/-- The precise obstruction modulo `t²`, with its error term exhibited explicitly. -/
theorem pushforward_four_of_binary (h : Pushforward beta a) (h₂ : a 2 = 1) :
    a 4 = t + beta 2 ^ 2 + t ^ 2 * beta 5 := by
  rw [pushforward_four h, beta_three_eq_zero h h₂, h₂]
  simp only [add_zero, one_mul]
  ac_rfl

/-- Squares in characteristic two have zero coefficient at `t`. -/
theorem coeff_one_square (f : R) : PowerSeries.coeff 1 (f ^ 2) = 0 := by
  simp [PowerSeries.coeff_one_pow]

/-- Exact binary unitality forces a nonzero fourth operation: its `t` coefficient is one. -/
theorem coeff_one_pushforward_four (h : Pushforward beta a) (h₂ : a 2 = 1) :
    PowerSeries.coeff 1 (a 4) = 1 := by
  rw [pushforward_four_of_binary h h₂]
  simp [map_add, t, coeff_one_square, PowerSeries.coeff_X_pow_mul']

/-- No coordinate change with `Φ⁰ = 0`, `Φ¹ = Id` makes the fixed `e` a strict unit. -/
theorem no_strictification : ¬ ∃ beta a : ℕ → R, Pushforward beta a ∧ StrictUnit a := by
  rintro ⟨beta, a, h, hu⟩
  have hh := coeff_one_pushforward_four h hu.2.1
  rw [hu.2.2 4 (by decide), map_zero] at hh
  exact zero_ne_one hh

/-- The example satisfies the curved relations and exact binary laws, but admits no
strictification with identity linear term and the same unit. -/
theorem counterexample :
    Stasheff alpha ∧
    (∀ x : R, operation 2 ![1, x] = x ∧ operation 2 ![x, 1] = x) ∧
    ¬ ∃ beta a : ℕ → R, Pushforward beta a ∧ StrictUnit a :=
  ⟨alpha_stasheff, binary_unit, no_strictification⟩

end JainFirst.CurvedStrictifyCounterexample
