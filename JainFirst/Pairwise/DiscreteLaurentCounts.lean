module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.CharP.Algebra
public import JainFirst.Pairwise.InvolutiveScalarCounts

/-!
# Complete counts with a bounded-below integral degree

A count may have infinitely many objects, provided its integer degrees are
bounded below and each degree fibre is finite. Its value is an ordinary formal
Laurent series. Reindexing, specialization, multiplication and free-involution
cancellation are coefficientwise identities on finite supports.

This module does not assume that an energy cutoff of a differential is itself
square-zero. The product identity is for the complete formal series.
-/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators Classical

namespace JainFirst.Pairwise.DiscreteLaurentCounts

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Formal Laurent series retain the characteristic of their coefficients. -/
instance laurentSeriesCharP (p : ℕ) [CharP R p] : CharP (LaurentSeries R) p :=
  charP_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p

/-- Apply a coefficient homomorphism, retaining the integer exponents. -/
def coefficientMap (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := by ext n; simp
  map_one' := by ext n; simp
  map_add' x y := by ext n; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp] theorem coefficientMap_coeff (f : R →+* S) (x : LaurentSeries R) (n : ℤ) :
    (coefficientMap f x).coeff n = f (x.coeff n) := rfl

@[simp] theorem coefficientMap_single (f : R →+* S) (n : ℤ) (r : R) :
    coefficientMap f (HahnSeries.single n r) = HahnSeries.single n (f r) := by
  ext k
  by_cases h : k = n <;> simp [h]

/-- Coefficient automorphisms fix the formal variable. -/
def coefficientEquiv (f : R ≃+* S) : LaurentSeries R ≃+* LaurentSeries S where
  __ := coefficientMap f.toRingHom
  invFun := coefficientMap f.symm.toRingHom
  left_inv x := by ext n; simp
  right_inv x := by ext n; simp

@[simp] theorem coefficientEquiv_coeff (f : R ≃+* S) (x : LaurentSeries R) (n : ℤ) :
    (coefficientEquiv f x).coeff n = f (x.coeff n) := rfl

@[simp] theorem coefficientEquiv_variable (f : R ≃+* S) :
    coefficientEquiv f (HahnSeries.single 1 (1 : R)) = HahnSeries.single 1 (1 : S) := by
  exact (coefficientMap_single f.toRingHom 1 1).trans (by rw [map_one])

/-- A Laurent monomial with a unit coefficient is a unit, at every integer degree. -/
def monomialUnit (n : ℤ) (r : Rˣ) : (LaurentSeries R)ˣ where
  val := HahnSeries.single n (r : R)
  inv := HahnSeries.single (-n) ((r⁻¹ : Rˣ) : R)
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

@[simp] theorem monomialUnit_val (n : ℤ) (r : Rˣ) :
    (monomialUnit n r : LaurentSeries R) = HahnSeries.single n (r : R) := rfl

theorem monomialUnit_add (m n : ℤ) (r s : Rˣ) :
    monomialUnit (m + n) (r * s) = monomialUnit m r * monomialUnit n s := by
  apply Units.ext
  exact (HahnSeries.single_mul_single).symm

variable {α β : Type*}

/-- Nonnegative energy with an affine upper bound in the integer degree gives
the required support conditions from energy-bounded finiteness. No Fredholm
index or equality between index and area is a premise. -/
theorem degree_support_of_energy (degree : α → ℤ) (energy : α → ℝ)
    (period C : ℝ) (hperiod : 0 < period) (henergy : ∀ a, 0 ≤ energy a)
    (hbound : ∀ a, energy a ≤ period * (degree a : ℝ) + C)
    (hfinite : ∀ B : ℝ, {a | energy a ≤ B}.Finite) :
    BddBelow (range degree) ∧ ∀ n : ℤ, {a | degree a = n}.Finite := by
  refine ⟨⟨⌊-C / period⌋, ?_⟩, fun n ↦ ?_⟩
  · rintro n ⟨a, rfl⟩
    have h : -C / period ≤ (degree a : ℝ) :=
      (div_le_iff₀ hperiod).2 (by nlinarith [henergy a, hbound a])
    exact_mod_cast (Int.floor_le (-C / period)).trans h
  · exact (hfinite (period * n + C)).subset fun a ha ↦ by
      change degree a = n at ha
      change energy a ≤ period * (n : ℝ) + C
      simpa only [ha] using hbound a

/-- The complete monomial family, with no finiteness assumption on its carrier. -/
def monomialFamily (degree : α → ℤ) (weight : α → R)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite) :
    HahnSeries.SummableFamily ℤ R α where
  toFun a := HahnSeries.single (degree a) (weight a)
  isPWO_iUnion_support' := by
    apply hbelow.isWF.isPWO.mono
    intro n hn
    obtain ⟨a, ha⟩ := mem_iUnion.mp hn
    have hna : n = degree a := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a, hna.symm⟩
  finite_co_support' n := (hfinite n).subset fun a ha ↦ by
    by_contra h
    exact ha (by simp [Ne.symm h])

@[simp] theorem monomialFamily_apply (degree : α → ℤ) (weight : α → R)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite) (a : α) :
    monomialFamily degree weight hbelow hfinite a =
      HahnSeries.single (degree a) (weight a) := rfl

/-- Sum every object, with a finite sum at each integral degree. -/
def count (degree : α → ℤ) (weight : α → R)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite) :
    LaurentSeries R := (monomialFamily degree weight hbelow hfinite).hsum

theorem count_coeff (degree : α → ℤ) (weight : α → R)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite) (n : ℤ) :
    (count degree weight hbelow hfinite).coeff n =
      ∑ a ∈ (hfinite n).toFinset, weight a := by
  let family := monomialFamily degree weight hbelow hfinite
  have hs : {a | (family a).coeff n ≠ 0} ⊆ (hfinite n).toFinset := by
    intro a ha
    apply (hfinite n).mem_toFinset.mpr
    by_contra h
    exact ha (by simp [family, Ne.symm h])
  change family.hsum.coeff n = _
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hs]
  apply Finset.sum_congr rfl
  intro a ha
  have h : degree a = n := (hfinite n).mem_toFinset.mp ha
  simp [family, h]

/-- A coefficient map sends a summable family to a summable family even when
it annihilates some coefficients. -/
def mapFamily (f : R →+* S) (s : HahnSeries.SummableFamily ℤ R α) :
    HahnSeries.SummableFamily ℤ S α where
  toFun a := coefficientMap f (s a)
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono fun n hn ↦ by
    obtain ⟨a, ha⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨a, fun h ↦ ha (by simp [h])⟩
  finite_co_support' n := (s.finite_co_support n).subset fun a ha h ↦ ha (by simp [h])

@[simp] theorem mapFamily_apply (f : R →+* S) (s : HahnSeries.SummableFamily ℤ R α) (a : α) :
    mapFamily f s a = coefficientMap f (s a) := rfl

theorem mapFamily_hsum (f : R →+* S) (s : HahnSeries.SummableFamily ℤ R α) :
    (mapFamily f s).hsum = coefficientMap f s.hsum := by
  ext n
  simp only [HahnSeries.SummableFamily.coeff_hsum, mapFamily_apply, coefficientMap_coeff]
  exact (f.toAddMonoidHom.map_finsum (s.finite_co_support n)).symm

/-- Specialization commutes with the complete count, not just finite truncations. -/
theorem count_map (f : R →+* S) (degree : α → ℤ) (weight : α → R)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite) :
    count degree (f ∘ weight) hbelow hfinite =
      coefficientMap f (count degree weight hbelow hfinite) := by
  have h : monomialFamily degree (f ∘ weight) hbelow hfinite =
      mapFamily f (monomialFamily degree weight hbelow hfinite) := by
    apply HahnSeries.SummableFamily.ext
    intro a
    exact (coefficientMap_single f (degree a) (weight a)).symm
  exact (congrArg HahnSeries.SummableFamily.hsum h).trans (mapFamily_hsum f _)

/-- A bijection of complete carriers with one coefficient scalar gives the
corresponding identity between complete formal sums. -/
theorem hsum_transport (f : R →+* S)
    (s : HahnSeries.SummableFamily ℤ R α) (t : HahnSeries.SummableFamily ℤ S β)
    (e : α ≃ β) (c : LaurentSeries S)
    (h : ∀ a, t (e a) = c * coefficientMap f (s a)) :
    t.hsum = c * coefficientMap f s.hsum := by
  have he : HahnSeries.SummableFamily.Equiv e (c • mapFamily f s) = t := by
    apply HahnSeries.SummableFamily.ext
    intro b
    simpa only [HahnSeries.SummableFamily.Equiv_toFun,
      HahnSeries.SummableFamily.smul_apply, mapFamily_apply, HahnSeries.of_symm_smul_of_eq_mul,
      e.apply_symm_apply] using (h (e.symm b)).symm
  rw [← he, HahnSeries.SummableFamily.hsum_equiv,
    HahnSeries.SummableFamily.hsum_smul, mapFamily_hsum]

/-- Products count all ordered pairs; local finiteness of the convolution
is supplied by the existing summable-family multiplication theorem. -/
theorem count_product (s : HahnSeries.SummableFamily ℤ R α)
    (t : HahnSeries.SummableFamily ℤ R β) :
    (s.mul t).hsum = s.hsum * t.hsum := HahnSeries.SummableFamily.hsum_mul s t

section Cancellation

variable [IsDomain R] [CharP R 2]

/-- A free involution cancels a complete summable family when its terms are
unit valued and transported by one scalar. Each coefficient uses a finite support. -/
theorem hsum_eq_zero_of_scalar_involution (s : HahnSeries.SummableFamily ℤ R α)
    (r : α → α) (hr : Involutive r) (hfree : ∀ a, r a ≠ a)
    (hs : ∀ a, s a ≠ 0) (c : LaurentSeries R)
    (htransport : ∀ a, s (r a) = c * s a) : s.hsum = 0 := by
  have hinv := InvolutiveScalarCounts.weight_invariant r hr (fun a ↦ s a) hs c htransport
  ext n
  rw [HahnSeries.coeff_zero, HahnSeries.SummableFamily.coeff_hsum,
    finsum_eq_sum _ (s.finite_co_support n)]
  apply Finset.sum_involution (fun a _ ↦ r a)
  · intro a _
    rw [hinv]
    exact CharTwo.add_self_eq_zero _
  · intro a _ _
    exact hfree a
  · intro a ha
    apply (s.finite_co_support n).mem_toFinset.mpr
    have hh := (s.finite_co_support n).mem_toFinset.mp ha
    change (s (r a)).coeff n ≠ 0
    rw [hinv]
    exact hh
  · intro a _
    exact hr a

/-- The complete unit-weight count version of free scalar-involution cancellation. -/
theorem count_eq_zero_of_scalar_involution (degree : α → ℤ) (weight : α → Rˣ)
    (hbelow : BddBelow (range degree)) (hfinite : ∀ n, {a | degree a = n}.Finite)
    (r : α → α) (hr : Involutive r) (hfree : ∀ a, r a ≠ a) (c : LaurentSeries R)
    (htransport : ∀ a, (monomialUnit (degree (r a)) (weight (r a)) : LaurentSeries R) =
      c * (monomialUnit (degree a) (weight a) : LaurentSeries R)) :
    count degree (fun a ↦ (weight a : R)) hbelow hfinite = 0 := by
  exact hsum_eq_zero_of_scalar_involution _ r hr hfree
    (fun a ↦ (monomialUnit (degree a) (weight a)).ne_zero) c htransport

end Cancellation

end JainFirst.Pairwise.DiscreteLaurentCounts
