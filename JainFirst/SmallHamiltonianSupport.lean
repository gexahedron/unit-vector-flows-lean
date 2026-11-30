module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith

/-!
# Four-chord support from a small Hamiltonian energy correction

These are algebraic deductions from the actual energy/class and index identities.
They do not construct those identities, regular Floer data, or a confinement estimate.
The geometric specialization is `period = Real.pi`, with even integral Maslov index.
-/

@[expose] public section

namespace SmallHamiltonianSupport

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonnegative energy with correction smaller than one positive Maslov period
cannot have negative even Maslov index. Only an upper correction bound is needed. -/
theorem maslov_nonneg {period energy correction : R} {maslov : ℤ}
    (hperiod : 0 < period) (henergy : 0 ≤ energy)
    (hidentity : energy = period * (maslov : R) + correction)
    (hsmall : correction < 2 * period) (heven : Even maslov) :
    0 ≤ maslov := by
  obtain ⟨m, hm⟩ := heven
  by_contra hneg
  have hmneg : m ≤ -1 := by omega
  have hmreal : (m : R) ≤ -1 := by exact_mod_cast hmneg
  have hcast : (maslov : R) = 2 * (m : R) := by
    exact_mod_cast (show maslov = 2 * m by omega)
  rw [hcast] at hidentity
  nlinarith

omit [IsStrictOrderedRing R] in
/-- Once the Maslov index is zero, the same identity bounds the strip energy
by any bound on its Hamiltonian correction. This is the input for confinement. -/
theorem energy_le_of_maslov_zero {period energy correction bound : R} {maslov : ℤ}
    (hidentity : energy = period * (maslov : R) + correction)
    (hzero : maslov = 0) (hbound : correction ≤ bound) : energy ≤ bound := by
  rw [hidentity, hzero, Int.cast_zero, mul_zero, zero_add]
  exact hbound

/-- The index equation permits only the class-zero leading step or a strictly
lower-degree correction. This is the triangular support needed by the cyclic-vector
argument; it does not depend on the number of chord generators. -/
theorem degree_support (input output maslov : ℤ)
    (hnonneg : 0 ≤ maslov) (heven : Even maslov)
    (hindex : output + maslov = input + 1) :
    output ≤ input + 1 ∧ (output = input + 1 ↔ maslov = 0) ∧
      (maslov ≠ 0 → output < input) := by
  obtain ⟨m, hm⟩ := heven
  omega
