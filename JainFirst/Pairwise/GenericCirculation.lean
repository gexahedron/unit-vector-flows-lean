module

public import JainFirst.FiniteFieldFlow
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generic binary circulations and local coefficient involutions

Independent variables attached to chosen binary circulations give one
nowhere-zero circulation in a rational function field. At each cubic vertex,
a polynomial transvection fixes the first edge value and exchanges the other
two. Its fraction-field extension acts on the actual chosen coefficient
field, so the vertex calculation needs no specialization of its counts.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical
open MvPolynomial

namespace JainFirst.Pairwise.GenericCirculation

variable {ι : Type} [Fintype ι]

abbrev Poly (ι : Type) := MvPolynomial ι (ZMod 2)
abbrev Coeff (ι : Type) := FractionRing (Poly ι)

instance coefficientCharP : CharP (Coeff ι) 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective (Poly ι) (Coeff ι)) 2

/-- A binary linear form in the independent variables. -/
def linearForm (a : ι → ZMod 2) : Poly ι := ∑ i, C (a i) * X i

/-- Evaluation of a binary linear form at a binary vector. -/
def pairing (a w : ι → ZMod 2) : ZMod 2 := ∑ i, a i * w i

@[simp] theorem eval_linearForm (a w : ι → ZMod 2) :
    eval w (linearForm a) = pairing a w := by
  simp [linearForm, pairing]

@[simp] theorem pairing_single (a : ι → ZMod 2) (j : ι) :
    pairing a (Pi.single j 1) = a j := by
  simp [pairing, Pi.single_apply]

@[simp] theorem pairing_add (a w z : ι → ZMod 2) :
    pairing a (w + z) = pairing a w + pairing a z := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

@[simp] theorem linearForm_zero : linearForm (0 : ι → ZMod 2) = 0 := by
  simp [linearForm]

@[simp] theorem linearForm_add (a b : ι → ZMod 2) :
    linearForm (a + b) = linearForm a + linearForm b := by
  simp [linearForm, add_mul, Finset.sum_add_distrib]

theorem linearForm_injective : Function.Injective (linearForm (ι := ι)) := by
  intro a b h
  funext j
  simpa using congrArg (eval (Pi.single j 1)) h

/-- The polynomial substitution associated with a rank-one transvection. -/
def substitution (a w : ι → ZMod 2) : Poly ι →+* Poly ι :=
  eval₂Hom C (fun i ↦ X i + C (w i) * linearForm a)

@[simp] theorem substitution_C (a w : ι → ZMod 2) (c : ZMod 2) :
    substitution a w (C c) = C c := by simp [substitution]

@[simp] theorem substitution_X (a w : ι → ZMod 2) (i : ι) :
    substitution a w (X i) = X i + C (w i) * linearForm a := by
  simp [substitution]

theorem substitution_linearForm (a w b : ι → ZMod 2) :
    substitution a w (linearForm b) =
      linearForm b + C (pairing b w) * linearForm a := by
  simp only [linearForm, map_sum, map_mul, substitution_C, substitution_X,
    mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [pairing, map_sum, map_mul, Finset.sum_mul, mul_assoc]

theorem substitution_involutive (a w : ι → ZMod 2) (haw : pairing a w = 0) :
    Function.Involutive (substitution a w) := by
  have h : (substitution a w).comp (substitution a w) = RingHom.id (Poly ι) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, substitution_X, map_add, map_mul, substitution_C,
        substitution_linearForm, haw, map_zero, zero_mul, add_zero, RingHom.id_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  intro p
  exact RingHom.congr_fun h p

/-- A genuine polynomial-ring automorphism when the transvection squares to one. -/
def transvection (a w : ι → ZMod 2) (haw : pairing a w = 0) : Poly ι ≃+* Poly ι :=
  { substitution a w with
    invFun := substitution a w
    left_inv := substitution_involutive a w haw
    right_inv := substitution_involutive a w haw }

/-- Its extension to the same rational function field. -/
def fieldTransvection (a w : ι → ZMod 2) (haw : pairing a w = 0) :
    Coeff ι ≃+* Coeff ι :=
  IsFractionRing.ringEquivOfRingEquiv (transvection a w haw)

@[simp] theorem fieldTransvection_algebraMap (a w : ι → ZMod 2)
    (haw : pairing a w = 0) (p : Poly ι) :
    fieldTransvection a w haw (algebraMap (Poly ι) (Coeff ι) p) =
      algebraMap (Poly ι) (Coeff ι) (substitution a w p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (transvection a w haw) p

theorem fieldTransvection_involutive (a w : ι → ZMod 2) (haw : pairing a w = 0) :
    Function.Involutive (fieldTransvection a w haw) := by
  have ht : (transvection a w haw).trans (transvection a w haw) = RingEquiv.refl _ := by
    apply RingEquiv.ext
    intro p
    exact substitution_involutive a w haw p
  have h := IsFractionRing.ringEquivOfRingEquiv_comp (Coeff ι) (Coeff ι) (Coeff ι)
    (transvection a w haw) (transvection a w haw)
  rw [ht, IsFractionRing.ringEquivOfRingEquiv_refl] at h
  intro p
  exact (RingEquiv.congr_fun h p).symm

private theorem binary_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem exists_coordinate_one {b : ι → ZMod 2} (hb : b ≠ 0) :
    ∃ j, b j = 1 := by
  by_contra! h
  apply hb
  funext j
  exact (binary_cases (b j)).resolve_right (h j)

/-- Distinct nonzero binary linear forms admit the needed transvection vector. -/
theorem exists_pairing_zero_one {a b : ι → ZMod 2}
    (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ w, pairing a w = 0 ∧ pairing b w = 1 := by
  obtain ⟨j, hj⟩ := exists_coordinate_one hb
  by_cases haj : a j = 0
  · exact ⟨Pi.single j 1, by simpa using haj, by simpa using hj⟩
  have haj1 : a j = 1 := (binary_cases (a j)).resolve_left haj
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
    by_contra! h
    exact hab (funext h)
  rcases binary_cases (a k) with hak | hak
  · have hbk : b k = 1 := (binary_cases (b k)).resolve_left (by
      intro h; exact hk (hak.trans h.symm))
    exact ⟨Pi.single k 1, by simpa using hak, by simpa using hbk⟩
  · have hbk : b k = 0 := (binary_cases (b k)).resolve_right (by
      intro h; exact hk (hak.trans h.symm))
    refine ⟨Pi.single j 1 + Pi.single k 1, ?_, ?_⟩
    · simp [haj1, hak, CharTwo.add_self_eq_zero]
    · simp [hj, hbk]

/-- The same coefficient field admits the required symmetry of any nonzero binary trine. -/
theorem exists_field_swap {a b c : ι → ZMod 2}
    (hb : b ≠ 0) (hc : c ≠ 0) (htrine : a + b = c) :
    ∃ σ : Coeff ι ≃+* Coeff ι, Function.Involutive σ ∧
      σ (algebraMap (Poly ι) (Coeff ι) (linearForm a)) =
        algebraMap (Poly ι) (Coeff ι) (linearForm a) ∧
      σ (algebraMap (Poly ι) (Coeff ι) (linearForm b)) =
        algebraMap (Poly ι) (Coeff ι) (linearForm c) ∧
      σ (algebraMap (Poly ι) (Coeff ι) (linearForm c)) =
        algebraMap (Poly ι) (Coeff ι) (linearForm b) := by
  have hab : a ≠ b := by
    intro h
    apply hc
    rw [← htrine, h]
    funext i
    exact CharTwo.add_self_eq_zero (b i)
  obtain ⟨w, haw, hbw⟩ := exists_pairing_zero_one hb hab
  have hfix : substitution a w (linearForm a) = linearForm a := by
    simp [substitution_linearForm, haw]
  have hswap : substitution a w (linearForm b) = linearForm c := by
    rw [substitution_linearForm, hbw, map_one, one_mul, add_comm,
      ← linearForm_add, htrine]
  refine ⟨fieldTransvection a w haw, fieldTransvection_involutive a w haw, ?_, ?_, ?_⟩
  · rw [fieldTransvection_algebraMap, hfix]
  · rw [fieldTransvection_algebraMap, hswap]
  · rw [fieldTransvection_algebraMap, ← hswap, substitution_involutive a w haw]

end JainFirst.Pairwise.GenericCirculation
