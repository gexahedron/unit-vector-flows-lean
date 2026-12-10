module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Uniform energy bounds from a fixed-end area calibration

A reference is chosen once in the entire solution carrier, before any neck
or auxiliary parameter. Empty carriers are handled without a fictitious
reference solution. A finite set of complete endpoint pairs then gives one
constant for the entire family.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Unconditional.CylindricalContinuationEnergy

set_option autoImplicit false

/-- A fixed-end area calibration turns a uniform physical area allowance
into a uniform degree-energy bound. The carrier may contain solutions at
arbitrarily many necks and auxiliary parameters, or may be empty. -/
theorem exists_energy_bound_of_area_calibration
    {X : Type*} (energy area : X → ℝ) (degree : X → ℤ) (κ B : ℝ)
    (harea : ∀ x, energy x ≤ area x + B)
    (hcalibration : ∀ x y, area x - area y = κ * ((degree x - degree y : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, energy x ≤ κ * (degree x : ℝ) + C := by
  classical
  by_cases hX : Nonempty X
  · let ref : X := Classical.choice hX
    refine ⟨max 0 (area ref - κ * (degree ref : ℝ) + B), le_max_left _ _, ?_⟩
    intro x
    have h := hcalibration x ref
    simp only [Int.cast_sub, mul_sub] at h
    have hb := harea x
    have hm := le_max_right 0 (area ref - κ * (degree ref : ℝ) + B)
    linarith
  · exact ⟨0, le_rfl, fun x ↦ False.elim (hX ⟨x⟩)⟩

/-- Constants for finitely many complete endpoint fibres can be chosen
before the fibre and every solution in it. The proof uses a finite sum of
nonnegative constants and makes no finiteness assumption on solutions. -/
theorem exists_uniform_energy_bound_of_finite_fibres
    {ι : Type*} [Finite ι] {X : ι → Type*}
    (energy : ∀ i, X i → ℝ) (degree : ∀ i, X i → ℤ) (κ : ℝ)
    (hbound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, energy i x ≤ κ * (degree i x : ℝ) + C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, energy i x ≤ κ * (degree i x : ℝ) + C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose C hC henergy using hbound
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), ?_⟩
  intro i x
  have hi : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)
  exact (henergy i x).trans (add_le_add le_rfl hi)

end JainFirst.Unconditional.CylindricalContinuationEnergy
