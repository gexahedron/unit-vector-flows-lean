module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Detecting injectivity by the top monomial in iterated dual numbers

This file uses only Mathlib. The algebra is constructed recursively by actual
dual-number extensions. Its distinguished element is the product of the
square-zero directions. Every nonzero element has a multiple equal to that
distinguished element, so testing one image detects injectivity for a ring
homomorphism, or for an additive map with multiplicatively stable kernel.
-/

@[expose] public section

namespace IteratedDualNumbers

open TrivSqZeroExt
open scoped BigOperators

universe u v

/-- The iterated square-zero algebra: `Tower K 0 = K`, with one dual-number
extension at every successor. -/
@[reducible] def Tower (K : Type u) : ℕ → Type u
  | 0 => K
  | n + 1 => DualNumber (Tower K n)

abbrev dualCommRing (R : Type u) [CommRing R] : CommRing (DualNumber R) :=
  inferInstance

@[reducible] instance towerCommRing (K : Type u) [CommRing K] (n : ℕ) :
    CommRing (Tower K n) :=
  Nat.rec (inferInstanceAs (CommRing K))
    (fun n ih => @dualCommRing (Tower K n) ih) n

abbrev dualAlgebra {k : Type u} [CommRing k] (A : Type u) [CommRing A] [Algebra k A] :
    Algebra k (DualNumber A) := inferInstance

@[reducible] instance towerAlgebra {k : Type u} [CommRing k] (n : ℕ) : Algebra k (Tower k n) :=
  Nat.rec (Algebra.id k) (fun n ih => @dualAlgebra k _ (Tower k n) _ ih) n

/-- The top square-zero monomial, defined without any quotient presentation. -/
def socle (K : Type u) [CommRing K] : (n : ℕ) → Tower K n
  | 0 => 1
  | n + 1 => TrivSqZeroExt.inr (socle K n)

/-- The actual square-zero generators. The newest direction has index zero;
the older directions are included through the scalar summand. -/
def generator (K : Type u) [CommRing K] : (n : ℕ) → Fin n → Tower K n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (TrivSqZeroExt.inr 1)
      (fun j => TrivSqZeroExt.inl (generator K n j)) i

theorem generator_mul_self (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    generator K n i * generator K n i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change (TrivSqZeroExt.inr 1 : DualNumber (Tower K n)) *
          TrivSqZeroExt.inr 1 = 0
        exact TrivSqZeroExt.inr_mul_inr _ _ _
      · change (TrivSqZeroExt.inl (generator K n j) : DualNumber (Tower K n)) *
          TrivSqZeroExt.inl (generator K n j) = 0
        rw [← TrivSqZeroExt.inl_mul, ih, TrivSqZeroExt.inl_zero]

/-- The distinguished element is literally the product of the square-zero
generators, not an abstractly postulated essential ideal element. -/
theorem prod_generator_eq_socle (K : Type u) [CommRing K] (n : ℕ) :
    (∏ i : Fin n, generator K n i) = socle K n := by
  induction n with
  | zero => simp [socle]
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      change (TrivSqZeroExt.inr 1 : DualNumber (Tower K n)) *
          (∏ i : Fin n, TrivSqZeroExt.inl (generator K n i)) =
        TrivSqZeroExt.inr (socle K n)
      have hp : (∏ i : Fin n, (TrivSqZeroExt.inl (generator K n i) :
          DualNumber (Tower K n))) =
          TrivSqZeroExt.inl (∏ i : Fin n, generator K n i) := by
        exact (map_prod (TrivSqZeroExt.inlHom (Tower K n) (Tower K n))
          (fun i : Fin n => generator K n i) Finset.univ).symm
      rw [hp, ih]
      apply TrivSqZeroExt.ext
      · simp
      · simp

theorem socle_ne_zero (K : Type u) [Field K] (n : ℕ) : socle K n ≠ 0 := by
  induction n with
  | zero =>
      exact one_ne_zero
  | succ n ih =>
      intro h
      apply ih
      exact congrArg TrivSqZeroExt.snd h

/-- Every nonzero element has a multiple equal to the top monomial.

At a successor step write `a = a₀ + a₁ ε`. If `a₀ ≠ 0`, multiply by
`b ε` with `a₀ b` equal to the previous top monomial. Otherwise `a₁ ≠ 0`,
and multiply by the corresponding scalar `b`. -/
theorem exists_mul_socle (K : Type u) [Field K] (n : ℕ)
    (a : Tower K n) (ha : a ≠ 0) : ∃ b : Tower K n, a * b = socle K n := by
  induction n with
  | zero =>
      exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩
  | succ n ih =>
      change DualNumber (Tower K n) at a
      by_cases hfst : a.fst = 0
      · have hsnd : a.snd ≠ 0 := by
          intro h
          apply ha
          exact TrivSqZeroExt.ext hfst h
        obtain ⟨b, hb⟩ := ih a.snd hsnd
        refine ⟨TrivSqZeroExt.inl b, ?_⟩
        apply TrivSqZeroExt.ext
        · simp [socle, hfst]
        · simpa [DualNumber.snd_mul, socle, hfst] using hb
      · obtain ⟨b, hb⟩ := ih a.fst hfst
        refine ⟨TrivSqZeroExt.inr b, ?_⟩
        apply TrivSqZeroExt.ext
        · simp [socle]
        · simpa [DualNumber.snd_mul, socle] using hb

/-- A multiplicatively stable kernel is trivial exactly when it does not
contain the distinguished top monomial. The codomain needs no multiplication. -/
theorem additive_injective_iff_socle_ne_zero (K : Type u) [Field K] (n : ℕ)
    {A : Type v} [AddCommGroup A] (f : Tower K n →+ A)
    (hstable : ∀ a b : Tower K n, f a = 0 → f (a * b) = 0) :
    Function.Injective f ↔ f (socle K n) ≠ 0 := by
  constructor
  · intro hinj hzero
    apply socle_ne_zero K n
    exact hinj (hzero.trans (map_zero f).symm)
  · intro htop
    apply (injective_iff_map_eq_zero f).2
    intro a ha
    by_contra hne
    obtain ⟨b, hb⟩ := exists_mul_socle K n a hne
    apply htop
    rw [← hb]
    exact hstable a b ha

/-- Injectivity of a ring homomorphism out of the actual iterated dual-number
algebra is detected by the image of its top monomial. -/
theorem ringHom_injective_iff_socle_ne_zero (K : Type u) [Field K] (n : ℕ)
    {R : Type v} [Ring R] (f : Tower K n →+* R) :
    Function.Injective f ↔ f (socle K n) ≠ 0 := by
  exact additive_injective_iff_socle_ne_zero K n f.toAddMonoidHom
    (fun a b ha => by
      change f (a * b) = 0
      change f a = 0 at ha
      rw [map_mul, ha, zero_mul])

end IteratedDualNumbers
