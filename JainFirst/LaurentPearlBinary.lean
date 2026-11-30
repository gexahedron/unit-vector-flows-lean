module

public import JainFirst.LaurentPearl
import all JainFirst.LaurentPearl

/-!
# Binary Leibniz and the trine differential

The trine calculation uses the Leibniz identities on the ordered pairs generating
the classical square and cube. The input and output Morse models may differ.
-/

public noncomputable section

open scoped BigOperators LaurentPolynomial

namespace JainFirst.FloerCountData

/-- The coefficientwise Leibniz identity for a product between three specified
Morse models, at one ordered pair of generators. -/
@[expose] def CountedMixedBinaryLeibnizAt {R I : Type*} [CommRing R] [Fintype I]
    (dLeft dRight dOut : I → I → R) (m : I → I → I → R) (i j : I) : Prop :=
  ∀ z, (∑ k, m i j k * dOut k z) =
    (∑ k, dLeft i k * m k j z) + ∑ k, dRight j k * m i k z

/-- The Leibniz identity when both inputs and the output use the same count. -/
abbrev CountedBinaryLeibnizAt {R I : Type*} [CommRing R] [Fintype I]
    (d : I → I → R) (m : I → I → I → R) (i j : I) : Prop :=
  CountedMixedBinaryLeibnizAt d d d m i j

section Laurent

variable {K I : Type*} [Field K] [Fintype I]

/-- At the first possible order of the differential, the corresponding coefficient
is a derivation for the constant product on the selected input pair. -/
theorem CountedMixedBinaryLeibnizAt.leadingCoeff
    {dLeft dRight dOut : I → I → K[T;T⁻¹]} {m : I → I → I → K[T;T⁻¹]} {i j : I}
    (h : CountedMixedBinaryLeibnizAt dLeft dRight dOut m i j) (r : ℤ)
    (hLeft : ∀ a b s, s < r → (dLeft a b).coeff s = 0)
    (hRight : ∀ a b s, s < r → (dRight a b).coeff s = 0)
    (hOut : ∀ a b s, s < r → (dOut a b).coeff s = 0)
    (hm : ∀ a b c s, s < 0 → (m a b c).coeff s = 0) :
    CountedMixedBinaryLeibnizAt (fun a b ↦ (dLeft a b).coeff r)
      (fun a b ↦ (dRight a b).coeff r) (fun a b ↦ (dOut a b).coeff r)
      (fun a b c ↦ (m a b c).coeff 0) i j := by
  intro z
  have h' := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff r) (h z)
  have ho (k : I) : (m i j k * dOut k z).coeff r = (m i j k).coeff 0 * (dOut k z).coeff r := by
    simpa only [zero_add] using coeff_mul_at_lower_bounds _ _ 0 r (hm i j k) (hOut k z)
  have hl (k : I) : (dLeft i k * m k j z).coeff r = (dLeft i k).coeff r * (m k j z).coeff 0 := by
    simpa only [add_zero] using coeff_mul_at_lower_bounds _ _ r 0 (hLeft i k) (hm k j z)
  have hr (k : I) : (dRight j k * m i k z).coeff r = (dRight j k).coeff r * (m i k z).coeff 0 := by
    simpa only [add_zero] using coeff_mul_at_lower_bounds _ _ r 0 (hRight j k) (hm i k z)
  simpa only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
    Finset.sum_apply', ho, hl, hr] using h'

end Laurent

variable {K A : Type*} [Field K]

/-- Simultaneous collapse for a family of trine Morse models. The product with
output `a` uses the two specified input models. The construction applies to the
three cyclic permutations of one regular Morse triple. -/
theorem trineLaurentUnary_eq_zero_of_mixedBinaryLeibniz
    (left right : A → A)
    (d : A → Fin 4 → Fin 4 → K[T;T⁻¹]) (m : A → Fin 4 → Fin 4 → Fin 4 → K[T;T⁻¹])
    (hdIndex : ∀ a i z r, (d a i z).coeff r ≠ 0 →
      0 ≤ r ∧ trinePearlDegree z + 2 * r = trinePearlDegree i + 1)
    (hmIndex : ∀ a i j z r, (m a i j z).coeff r ≠ 0 →
      0 ≤ r ∧ trinePearlDegree z + 2 * r = trinePearlDegree i + trinePearlDegree j)
    (hMorse : ∀ a i z, (d a i z).coeff 0 = 0)
    (hFirst : ∀ a, (d a 1 0).coeff 1 = 0)
    (hSquare : ∀ a, (m a 1 1 2).coeff 0 ≠ 0) (hCube : ∀ a, (m a 1 2 3).coeff 0 ≠ 0)
    (hLeibnizSquare : ∀ a, CountedMixedBinaryLeibnizAt (d (left a)) (d (right a)) (d a) (m a) 1 1)
    (hLeibnizCube : ∀ a, CountedMixedBinaryLeibnizAt (d (left a)) (d (right a)) (d a) (m a) 1 2) :
    ∀ a i z, d a i z = 0 := by
  let D (r : ℤ) (a : A) (i z : Fin 4) := (d a i z).coeff r
  let P (a : A) (i j z : Fin 4) := (m a i j z).coeff 0
  have hneg (a : A) (i z : Fin 4) (r : ℤ) (hr : r < 0) : D r a i z = 0 :=
    by_contra fun h ↦ (not_le_of_gt hr) (hdIndex a i z r h).1
  have hmneg (a : A) (i j z : Fin 4) (r : ℤ) (hr : r < 0) : (m a i j z).coeff r = 0 :=
    by_contra fun h ↦ (not_le_of_gt hr) (hmIndex a i j z r h).1
  have hProduct (a : A) (i j k : Fin 4) (hk : k.val ≠ i.val + j.val) : P a i j k = 0 := by
    by_contra hn
    have he := (hmIndex a i j k 0 hn).2
    simp only [trinePearlDegree, mul_zero, add_zero] at he
    omega
  have hD (r : ℕ) : ∀ a i z, D r a i z = 0 := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r = 0
      · subst r
        exact hMorse
      have hlow (a : A) (i z : Fin 4) (s : ℤ) (hs : s < (r : ℤ)) : D s a i z = 0 := by
        by_cases hs' : s < 0
        · exact hneg a i z s hs'
        · lift s to ℕ using (by omega)
          exact ih s (by omega) a i z
      have h0 (a : A) (z : Fin 4) : D r a 0 z = 0 := by
        by_contra hn
        have he := (hdIndex a 0 z r hn).2
        simp [trinePearlDegree] at he
        omega
      have h1 (a : A) (z : Fin 4) : D r a 1 z = 0 := by
        by_contra hn
        have he := (hdIndex a 1 z r hn).2
        simp [trinePearlDegree] at he
        have hr1 : r = 1 := by omega
        have hz : z = 0 := Fin.ext (by simpa using (show z.val = 0 by omega))
        subst r
        subst z
        exact hn (hFirst a)
      have hpower (a : A) (i j k : Fin 4) (hk : k.val = i.val + j.val)
          (hp : P a i j k ≠ 0)
          (hL : CountedMixedBinaryLeibnizAt (d (left a)) (d (right a)) (d a) (m a) i j)
          (hi : ∀ z, D r (left a) i z = 0) (hj : ∀ z, D r (right a) j z = 0)
          (z : Fin 4) : D r a k z = 0 := by
        have h := hL.leadingCoeff r (hlow (left a)) (hlow (right a)) (hlow a) (hmneg a) z
        change (∑ l, P a i j l * D r a l z) =
          (∑ l, D r (left a) i l * P a l j z) + ∑ l, D r (right a) j l * P a i l z at h
        simp only [hi, hj, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [Finset.sum_eq_single k] at h
        · exact (mul_eq_zero.mp h).resolve_left hp
        · intro l _ hl
          rw [hProduct a i j l (fun he ↦ hl (Fin.ext (he.trans hk.symm))), zero_mul]
        · simp
      have h2 (a : A) :=
        hpower a 1 1 2 rfl (hSquare a) (hLeibnizSquare a) (h1 (left a)) (h1 (right a))
      have h3 (a : A) :=
        hpower a 1 2 3 rfl (hCube a) (hLeibnizCube a) (h1 (left a)) (h2 (right a))
      intro a i
      fin_cases i
      · exact h0 a
      · exact h1 a
      · exact h2 a
      · exact h3 a
  intro a i z
  ext r
  change D r a i z = 0
  by_cases hr : r < 0
  · exact hneg a i z r hr
  · lift r to ℕ using (by omega)
    exact hD r a i z

/-- The same calculation for a product on one fixed Morse model. -/
theorem trineLaurentUnary_eq_zero_of_binaryLeibniz
    (d : Fin 4 → Fin 4 → K[T;T⁻¹]) (m : Fin 4 → Fin 4 → Fin 4 → K[T;T⁻¹])
    (hdIndex : ∀ i z r, (d i z).coeff r ≠ 0 →
      0 ≤ r ∧ trinePearlDegree z + 2 * r = trinePearlDegree i + 1)
    (hmIndex : ∀ i j z r, (m i j z).coeff r ≠ 0 →
      0 ≤ r ∧ trinePearlDegree z + 2 * r = trinePearlDegree i + trinePearlDegree j)
    (hMorse : ∀ i z, (d i z).coeff 0 = 0)
    (hFirst : (d 1 0).coeff 1 = 0)
    (hSquare : (m 1 1 2).coeff 0 ≠ 0) (hCube : (m 1 2 3).coeff 0 ≠ 0)
    (hLeibnizSquare : CountedBinaryLeibnizAt d m 1 1)
    (hLeibnizCube : CountedBinaryLeibnizAt d m 1 2) :
    ∀ i z, d i z = 0 :=
  trineLaurentUnary_eq_zero_of_mixedBinaryLeibniz id id (fun _ : Unit ↦ d) (fun _ ↦ m)
    (fun _ ↦ hdIndex) (fun _ ↦ hmIndex) (fun _ ↦ hMorse) (fun _ ↦ hFirst)
    (fun _ ↦ hSquare) (fun _ ↦ hCube) (fun _ ↦ hLeibnizSquare) (fun _ ↦ hLeibnizCube) ()

end JainFirst.FloerCountData
