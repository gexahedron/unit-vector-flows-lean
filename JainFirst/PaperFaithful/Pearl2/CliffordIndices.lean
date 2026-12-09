module

public import JainFirst.EquatorTorusDisc
import all JainFirst.EquatorTorusDisc

/-!
# Positive hemisphere coordinates and one-circle unary configurations

For the product complex structure, every hemisphere coordinate of an actual equator
disc is nonnegative. Vanishing Maslov index therefore forces the entire integral
relative class to vanish. A nonzero disc has Maslov index at least two. In one circle
factor, the rigid unary dimension equation permits at most one nonzero disc component;
when present that component is in one of the two actual hemisphere classes.

These are statements about the actual component maps and their summed integral class.
No compactification, transversality, split product, or pearl/chord comparison is assumed.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.EquatorTorusDisc
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- AD08, adaptation. Every actual product-complex equator disc has nonnegative
hemisphere coordinates, before any character specialization. -/
theorem equatorDisc_coordinate_nonneg {n : ℕ} (u : EquatorTorusDisc n)
    (v : Fin n × Bool) : 0 ≤ (torusHemisphereDegree v u.relClass : ℤ) := by
  rw [u.degree_relClass]
  exact (u v.1).hemisphereDegree_nonneg v.2

/-- AD08, adaptation. The Maslov index of every actual product-complex equator disc
is nonnegative. -/
theorem equatorDisc_maslov_nonneg {n : ℕ} (u : EquatorTorusDisc n) :
    0 ≤ (equatorTorusRelativeMaslov n u.relClass : ℤ) := by
  rw [equatorTorusRelativeMaslov_eq_sum]
  exact mul_nonneg (by decide) (Finset.sum_nonneg fun v _ ↦ equatorDisc_coordinate_nonneg u v)

/-- AD08, adaptation. A Maslov-zero actual equator disc has zero full integral class.
The assertion is not made for arbitrary classes in the kernel of the Maslov map. -/
theorem equatorDisc_class_zero_of_maslov_zero {n : ℕ} (u : EquatorTorusDisc n)
    (h : (equatorTorusRelativeMaslov n u.relClass : ℤ) = 0) : u.relClass = 0 := by
  let d (v : Fin n × Bool) : ℤ := torusHemisphereDegree v u.relClass
  have hs : ∑ v, d v = 0 := by
    rw [equatorTorusRelativeMaslov_eq_sum] at h
    change 2 * (∑ v, d v) = 0 at h
    omega
  have hz (v : Fin n × Bool) : (torusHemisphereDegree v u.relClass : ℤ) = 0 := by
    have hv := equatorDisc_coordinate_nonneg u v
    have hle : (torusHemisphereDegree v u.relClass : ℤ) ≤
        ∑ w : Fin n × Bool, (torusHemisphereDegree w u.relClass : ℤ) :=
      Finset.single_le_sum (fun w _ ↦ equatorDisc_coordinate_nonneg u w) (Finset.mem_univ v)
    change 0 ≤ d v at hv
    change d v ≤ ∑ w, d w at hle
    change d v = 0
    omega
  apply (equatorTorusHomologyCoordinates n).injective
  funext v
  rw [equatorTorusHomologyCoordinates_apply, hz]
  simp

/-- AD08, adaptation. Each nonzero actual product-complex equator disc has index at
least two. In particular there are no positive discs of index one. -/
theorem equatorDisc_two_le_maslov {n : ℕ} (u : EquatorTorusDisc n)
    (h : u.relClass ≠ 0) : 2 ≤ (equatorTorusRelativeMaslov n u.relClass : ℤ) := by
  let m : ℤ := equatorTorusRelativeMaslov n u.relClass
  let d : ℤ := ∑ v, (torusHemisphereDegree v u.relClass : ℤ)
  have hn := equatorDisc_maslov_nonneg u
  have hp : (equatorTorusRelativeMaslov n u.relClass : ℤ) ≠ 0 :=
    fun hz ↦ h (equatorDisc_class_zero_of_maslov_zero u hz)
  have he := equatorTorusRelativeMaslov_eq_sum u.relClass
  change 0 ≤ m at hn
  change m ≠ 0 at hp
  change m = 2 * d at he
  change 2 ≤ m
  omega

/-- AD08, adaptation. The actual disc class is either zero or has positive Maslov
index, including for a product with no circle factors. -/
theorem equatorDisc_positiveClass {n : ℕ} (u : EquatorTorusDisc n) :
    u.relClass = 0 ∨ 0 < (equatorTorusRelativeMaslov n u.relClass : ℤ) := by
  by_cases h : u.relClass = 0
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le (by decide : (0 : ℤ) < 2) (equatorDisc_two_le_maslov u h))

/-- AD08, adaptation. Each nonzero component costs at least two units of actual
Maslov index. Integral classes are added before applying the Maslov homomorphism. -/
theorem equatorComponents_maslov_lower_bound {n : ℕ} (us : List (EquatorTorusDisc n))
    (h : ∀ u ∈ us, u.relClass ≠ 0) :
    2 * (us.length : ℤ) ≤
      (equatorTorusRelativeMaslov n ((us.map fun u ↦ u.relClass).sum) : ℤ) := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have hu := equatorDisc_two_le_maslov u (h u (by simp))
    have ht := ih (fun v hv ↦ h v (by simp [hv]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
      map_add] at ⊢
    linarith

/-- AD08, adaptation. A rigid unary configuration in a one-circle factor has at most
one nonzero actual disc component. This excludes every multiple-disc contribution
using its dimension equation, independently of parity cancellation. -/
theorem oneCircleUnary_length_le_one (us : List (EquatorTorusDisc 1))
    (h : ∀ u ∈ us, u.relClass ≠ 0) (i z : Fin 2)
    (hdim : (z.val : ℤ) +
      equatorTorusRelativeMaslov 1 ((us.map fun u ↦ u.relClass).sum) = (i.val : ℤ) + 1) :
    us.length ≤ 1 := by
  have hl := equatorComponents_maslov_lower_bound us h
  have hi := i.isLt
  have hz := z.isLt
  omega

/-- AD08, adaptation. The only nonempty rigid unary component list in one circle
consists of a single hemisphere, from the index-one generator to index zero. -/
theorem oneCircleUnary_nonempty_classification (us : List (EquatorTorusDisc 1))
    (h : ∀ u ∈ us, u.relClass ≠ 0) (hne : us ≠ []) (i z : Fin 2)
    (hdim : (z.val : ℤ) +
      equatorTorusRelativeMaslov 1 ((us.map fun u ↦ u.relClass).sum) = (i.val : ℤ) + 1) :
    ∃ (u : EquatorTorusDisc 1) (b : Bool),
      us = [u] ∧ u.relClass = hemisphereClass ((0 : Fin 1), b) ∧ i = 1 ∧ z = 0 := by
  have hl := oneCircleUnary_length_le_one us h i z hdim
  obtain ⟨u, rfl⟩ : ∃ u, us = [u] := by
    cases us with
    | nil => exact (hne rfl).elim
    | cons u tail =>
      have he : tail = [] := List.length_eq_zero_iff.mp
        (by simp only [List.length_cons] at hl; omega)
      exact ⟨u, by rw [he]⟩
  have hu := equatorDisc_two_le_maslov u (h u (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdim
  have hi := i.isLt
  have hz := z.isLt
  let m : ℤ := equatorTorusRelativeMaslov 1 u.relClass
  change 2 ≤ m at hu
  change (z.val : ℤ) + m = (i.val : ℤ) + 1 at hdim
  have hm' : m = 2 := by omega
  have hm : (equatorTorusRelativeMaslov 1 u.relClass : ℤ) = 2 := hm'
  have hi1 : i.val = 1 := by omega
  have hz0 : z.val = 0 := by omega
  obtain ⟨⟨v, b⟩, hb⟩ := u.maslov_eq_two_iff.mp hm
  have hv : v = 0 := Subsingleton.elim _ _
  refine ⟨u, b, rfl, ?_, Fin.ext hi1, Fin.ext hz0⟩
  simpa only [hv] using hb

end JainFirst.PaperFaithful.Pearl2
