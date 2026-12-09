module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic

/-!
# Universal coefficients for a nonzero characteristic-two trine

The localization `F₂[X,Y,1/(XY(X+Y))]` is a domain. Its three distinguished
units sum to zero. The substitution `Y ↦ X+Y` is an automorphism exchanging
the last two units. Every nonzero trine in a characteristic-two commutative
ring is obtained by a unique specialization. No fraction field is needed.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.UniversalTrineCoefficients

open MvPolynomial

set_option backward.isDefEq.respectTransparency false

abbrev Poly := MvPolynomial (Fin 2) (ZMod 2)

def denominator : Poly := X 0 * X 1 * (X 0 + X 1)

/-- The literal universal coefficient ring. -/
abbrev Coeff := Localization.Away denominator

private theorem x_add_y_ne_zero : (X 0 + X 1 : Poly) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval ![1, 0]) h
  norm_num at he

theorem denominator_ne_zero : denominator ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) x_add_y_ne_zero

instance : IsDomain Coeff := IsLocalization.Away.isDomain Coeff denominator_ne_zero

theorem algebraMap_injective : Function.Injective (algebraMap Poly Coeff) :=
  IsLocalization.injective Coeff
    (powers_le_nonZeroDivisors_of_noZeroDivisors denominator_ne_zero)

instance : CharP Coeff 2 := charP_of_injective_algebraMap algebraMap_injective 2

/-- Polynomial substitution fixing `X` and sending `Y` to `X+Y`. -/
def polynomialSwap : Poly →+* Poly :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 0 + X 1]

@[simp] theorem polynomialSwap_x : polynomialSwap (X 0) = X 0 := by
  simp [polynomialSwap]

@[simp] theorem polynomialSwap_y : polynomialSwap (X 1) = X 0 + X 1 := by
  simp [polynomialSwap]

@[simp] theorem polynomialSwap_sum : polynomialSwap (X 0 + X 1) = X 1 := by
  simp [map_add, ← add_assoc, CharTwo.add_self_eq_zero]

theorem polynomialSwap_involutive : Function.Involutive polynomialSwap := by
  have h : polynomialSwap.comp polynomialSwap = RingHom.id Poly := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [polynomialSwap]
    · intro i
      fin_cases i <;> simp
  intro p
  exact RingHom.congr_fun h p

/-- The coefficient substitution is an actual ring equivalence. -/
def polynomialSwapEquiv : Poly ≃+* Poly :=
  { polynomialSwap with
    invFun := polynomialSwap
    left_inv := polynomialSwap_involutive
    right_inv := polynomialSwap_involutive }

@[simp] theorem polynomialSwap_denominator : polynomialSwap denominator = denominator := by
  simp only [denominator, map_mul, polynomialSwap_x, polynomialSwap_y, polynomialSwap_sum]
  ring

theorem swap_powers :
    (Submonoid.powers denominator).map polynomialSwapEquiv.toMonoidHom =
      Submonoid.powers denominator := by
  ext p
  constructor
  · rintro ⟨q, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp [polynomialSwapEquiv]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨denominator ^ n, ⟨n, rfl⟩, ?_⟩
    simp [polynomialSwapEquiv]

/-- The semilinear coefficient action for the factor permutation. -/
def swap : Coeff ≃+* Coeff :=
  IsLocalization.ringEquivOfRingEquiv Coeff Coeff polynomialSwapEquiv swap_powers

@[simp] theorem swap_algebraMap (p : Poly) :
    swap (algebraMap Poly Coeff p) = algebraMap Poly Coeff (polynomialSwap p) :=
  IsLocalization.ringEquivOfRingEquiv_eq swap_powers p

theorem swap_involutive : Function.Involutive swap := by
  have h : swap.toRingHom.comp swap.toRingHom = RingHom.id Coeff := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denominator)
    apply RingHom.ext
    intro p
    change swap (swap (algebraMap Poly Coeff p)) = algebraMap Poly Coeff p
    rw [swap_algebraMap, swap_algebraMap, polynomialSwap_involutive]
  intro a
  exact RingHom.congr_fun h a

theorem first_isUnit : IsUnit (algebraMap Poly Coeff (X 0)) :=
  IsLocalization.Away.isUnit_of_dvd denominator
    ⟨X 1 * (X 0 + X 1), by simp [denominator, mul_assoc]⟩

theorem second_isUnit : IsUnit (algebraMap Poly Coeff (X 1)) :=
  IsLocalization.Away.isUnit_of_dvd denominator
    ⟨X 0 * (X 0 + X 1), by dsimp [denominator]; ring⟩

theorem third_isUnit : IsUnit (algebraMap Poly Coeff (X 0 + X 1)) :=
  IsLocalization.Away.isUnit_of_dvd denominator
    ⟨X 0 * X 1, by dsimp [denominator]; ring⟩

/-- The universal nonzero trine `(X,Y,X+Y)`. -/
def trine : Fin 3 → Coeffˣ :=
  ![first_isUnit.unit, second_isUnit.unit, third_isUnit.unit]

@[simp] theorem trine_zero : (trine 0 : Coeff) = algebraMap Poly Coeff (X 0) :=
  first_isUnit.unit_spec

@[simp] theorem trine_one : (trine 1 : Coeff) = algebraMap Poly Coeff (X 1) :=
  second_isUnit.unit_spec

@[simp] theorem trine_two : (trine 2 : Coeff) = algebraMap Poly Coeff (X 0 + X 1) :=
  third_isUnit.unit_spec

theorem trine_sum_zero : (trine 0 : Coeff) + trine 1 + trine 2 = 0 := by
  simp only [trine_zero, trine_one, trine_two, map_add]
  exact CharTwo.add_self_eq_zero _

/-- The permutation of the last two trine coordinates. -/
def swapIndex : Equiv.Perm (Fin 3) := Equiv.swap 1 2

@[simp] theorem swap_trine (i : Fin 3) :
    swap (trine i : Coeff) = trine (swapIndex i) := by
  fin_cases i <;> norm_num [swapIndex, Equiv.swap_apply_def,
    ← add_assoc, CharTwo.add_self_eq_zero]

variable {K : Type*} [CommRing K] [CharP K 2]

/-- Evaluation before localization. -/
def polynomialSpecialize (f : Fin 3 → Kˣ) : Poly →+* K :=
  MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) K) ![(f 0 : K), (f 1 : K)]

private theorem third_eq_sum (f : Fin 3 → Kˣ)
    (hf : (f 0 : K) + f 1 + f 2 = 0) : (f 0 : K) + f 1 = f 2 := by
  simpa only [CharTwo.neg_eq] using add_eq_zero_iff_eq_neg.mp hf

theorem specialize_denominator_isUnit (f : Fin 3 → Kˣ)
    (hf : (f 0 : K) + f 1 + f 2 = 0) :
    IsUnit (polynomialSpecialize f denominator) := by
  have h : polynomialSpecialize f denominator = (f 0 : K) * f 1 * f 2 := by
    simp [polynomialSpecialize, denominator, third_eq_sum f hf]
  rw [h]
  exact ((f 0).isUnit.mul (f 1).isUnit).mul (f 2).isUnit

/-- Specialization exists for every nonzero trine, including algebraically
 dependent values: no map from a rational-function field is assumed. -/
def specialize (f : Fin 3 → Kˣ) (hf : (f 0 : K) + f 1 + f 2 = 0) : Coeff →+* K :=
  IsLocalization.Away.lift denominator (specialize_denominator_isUnit f hf)

@[simp] theorem specialize_algebraMap (f : Fin 3 → Kˣ)
    (hf : (f 0 : K) + f 1 + f 2 = 0) (p : Poly) :
    specialize f hf (algebraMap Poly Coeff p) = polynomialSpecialize f p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem specialize_trine (f : Fin 3 → Kˣ)
    (hf : (f 0 : K) + f 1 + f 2 = 0) (i : Fin 3) :
    specialize f hf (trine i : Coeff) = f i := by
  fin_cases i <;> simp [polynomialSpecialize, third_eq_sum f hf]

/-- A ring map from the universal localization is determined by the two
independent trine coordinates. -/
theorem specialize_unique (f : Fin 3 → Kˣ)
    (hf : (f 0 : K) + f 1 + f 2 = 0) (φ : Coeff →+* K)
    (h₀ : φ (trine 0) = f 0) (h₁ : φ (trine 1) = f 1) :
    φ = specialize f hf := by
  apply IsLocalization.ringHom_ext (Submonoid.powers denominator)
  apply MvPolynomial.ringHom_ext
  · intro a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl <;> simp
  · intro i
    fin_cases i
    · change φ (algebraMap Poly Coeff (X 0)) = specialize f hf (algebraMap Poly Coeff (X 0))
      rw [← trine_zero, specialize_trine]
      exact h₀
    · change φ (algebraMap Poly Coeff (X 1)) = specialize f hf (algebraMap Poly Coeff (X 1))
      rw [← trine_one, specialize_trine]
      exact h₁

end JainFirst.Pairwise.UniversalTrineCoefficients
