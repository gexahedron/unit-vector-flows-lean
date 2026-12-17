module

public import JainFirst.FloerCountData
public import JainFirst.FloerTensor
public import Mathlib.Algebra.Polynomial.Laurent
import all JainFirst.CurvedAInfinity
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Laurent pearl counts and their leading differential

The finite class sums can retain a variable for the Maslov index while specializing the
relative weights. The arity-two Stasheff identity, at its first possible exponent, is the
Leibniz rule for that coefficient of the differential and the classical binary product.
-/

public noncomputable section

open CategoryTheory
open scoped LaurentPolynomial

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.FloerCountData

/-- Laurent coefficients have characteristic two over a characteristic-two field. -/
instance laurentCharTwo {K : Type*} [Field K] [CharP K 2] : CharP K[T;T⁻¹] 2 :=
  CharP.of_ringHom_of_ne_zero LaurentPolynomial.C 2 (by decide)

/-- Counts on the powers of one endomorphism module, with a fixed generator type. -/
abbrev SingleObject (R I : Type*) := FloerCountData R Unit (fun _ _ ↦ I)

section SingleObject

variable {R I : Type*} [CommRing R] (c : SingleObject R I)

/-- A count on the constant path at the single object. -/
abbrev singleCoeff {n : ℕ} (x : Fin n → I) (z : I) : R :=
  c.coeff n (fun _ ↦ ()) x z

/-- Taking a count on the constant path commutes with changing coefficients. -/
@[simp]
theorem singleCoeff_map {S : Type*} [CommRing S] (φ : R →+* S)
    {n : ℕ} (x : Fin n → I) (z : I) :
    (c.map φ).singleCoeff x z = φ (c.singleCoeff x z) :=
  rfl

variable [Fintype I] (degree : I → ZMod 2)

/-- The coordinate of the nullary operation is the corresponding nullary count. -/
theorem singleCurvature_apply (z : I) :
    (show I →₀ R from (c.operations (fun _ _ ↦ degree)).curvature ()) z =
      c.singleCoeff ![] z := by
  let x : Fin 0 → I := ![]
  have h : (fun i : Fin 0 ↦ Finsupp.single (x i) (1 : R)) = (fun i ↦ i.elim0) :=
    funext fun i ↦ i.elim0
  have hX : (![()] : Fin 1 → Unit) = fun _ ↦ () := Subsingleton.elim _ _
  simp only [ParityLinearQuiver.Operations.curvature, ← h,
    operations_on_generators, generatorValue_apply, hX, x, singleCoeff]

/-- The matrix of the unary operation in the generator basis consists of the unary counts. -/
theorem singleDifferential_apply (i z : I) :
    (show I →₀ R from
      (c.operations (fun _ _ ↦ degree)).differential () () (Finsupp.single i 1)) z =
      c.singleCoeff ![i] z := by
  let e := Finsupp.single i (1 : R)
  change (show I →₀ R from c.operations (fun _ _ ↦ degree) 1 ![(), ()]
    (Fin.snoc (fun j ↦ j.elim0) e)) z = _
  have h : Fin.snoc (fun j : Fin 0 ↦ j.elim0) e =
      fun j : Fin 1 ↦ Finsupp.single (![i] j) (1 : R) := by
    funext j
    fin_cases j
    rfl
  have hX : (![(), ()] : Fin 2 → Unit) = fun _ ↦ () := Subsingleton.elim _ _
  simp only [h, operations_on_generators, generatorValue_apply, hX, singleCoeff]

/-- The coefficient of the binary operation on basis vectors is the corresponding count. -/
theorem singleComp_apply (i j z : I) :
    (show I →₀ R from (c.operations (fun _ _ ↦ degree)).comp () () ()
      (Finsupp.single i 1) (Finsupp.single j 1)) z = c.singleCoeff ![i, j] z := by
  let e := Finsupp.single i (1 : R)
  let f := Finsupp.single j (1 : R)
  change (show I →₀ R from c.operations (fun _ _ ↦ degree) 2 ![(), (), ()]
    (Fin.cons e (Fin.snoc (fun k ↦ k.elim0) f))) z = _
  have h : Fin.cons e (Fin.snoc (fun k : Fin 0 ↦ k.elim0) f) =
      fun k : Fin 2 ↦ Finsupp.single (![i, j] k) (1 : R) := by
    funext k
    fin_cases k <;> rfl
  have hX : (![(), (), ()] : Fin 3 → Unit) = fun _ ↦ () := Subsingleton.elim _ _
  simp only [h, operations_on_generators, generatorValue_apply, hX, singleCoeff]

/-- The nullary operation is zero if every nullary coefficient vanishes. -/
theorem singleCurvature_eq_zero (h : ∀ z, c.singleCoeff ![] z = 0) :
    (c.operations (fun _ _ ↦ degree)).curvature () = 0 := by
  apply Finsupp.ext
  intro z
  rw [singleCurvature_apply, h, Finsupp.zero_apply]

/-- The differential is zero if every unary matrix entry vanishes. -/
theorem singleDifferential_eq_zero (h : ∀ i z, c.singleCoeff ![i] z = 0) :
    (c.operations (fun _ _ ↦ degree)).differential () () = 0 := by
  apply Finsupp.basisSingleOne.ext
  intro i
  apply Finsupp.ext
  intro z
  change (show I →₀ R from
    (c.operations (fun _ _ ↦ degree)).differential () () (Finsupp.single i 1)) z = 0
  exact (c.singleDifferential_apply degree i z).trans (h i z)

/-- A one-object family of counts with zero curvature defines an uncurved category. -/
@[expose]
def singleCategory [CharP R 2] (hdegree : c.RespectsParity (fun _ _ ↦ degree))
    (hboundary : c.BoundaryIdentity) (hcurv : ∀ z, c.singleCoeff ![] z = 0) :
    AInfinityCategory (cochainQuiver (R := R) (fun _ _ : Unit ↦ degree)) where
  toCurvedAInfinityCategory := c.toCurvedAInfinityCategory _ hdegree hboundary
  curvature_zero x := by
    cases x
    exact c.singleCurvature_eq_zero degree hcurv

end SingleObject

section Specialization

variable {K Λ : Type*} [Field K] [CharP K 2] [AddCommMonoid Λ]

private def weightedMonomial (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ) :
    Multiplicative Λ →* K[T;T⁻¹] where
  toFun B := AddMonoidAlgebra.single (exponent B.toAdd) ↑(Additive.toMul (w B.toAdd))
  map_one' := by
    change AddMonoidAlgebra.single (exponent 0) (↑(Additive.toMul (w 0) : Kˣ) : K) = _
    rw [map_zero, map_zero]
    rfl
  map_mul' B C := by
    change AddMonoidAlgebra.single (exponent (B.toAdd + C.toAdd))
      (↑(Additive.toMul (w (B.toAdd + C.toAdd)) : Kˣ) : K) = _
    simp only [map_add, toMul_add, Units.val_mul, AddMonoidAlgebra.single_mul_single]

/-- Specialize a mod-two count in class `B` to its weight times `T ^ exponent B`. -/
def weightedLaurentSpecialization (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ) :
    AddMonoidAlgebra (ZMod 2) Λ →+* K[T;T⁻¹] :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp (ZMod.castHom (dvd_refl 2) K))
    (weightedMonomial w exponent) (fun _ _ ↦ Commute.all _ _)

/-- The weighted Laurent image of a single class. -/
@[simp]
theorem weightedLaurentSpecialization_single (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ)
    (B : Λ) (n : ZMod 2) :
    weightedLaurentSpecialization w exponent (AddMonoidAlgebra.single B n) =
      AddMonoidAlgebra.single (exponent B)
        (ZMod.castHom (dvd_refl 2) K n * ↑(Additive.toMul (w B) : Kˣ)) := by
  rw [weightedLaurentSpecialization, AddMonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.comp_apply, ← LaurentPolynomial.single_eq_C, weightedMonomial,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    AddMonoidAlgebra.single_mul_single, zero_add]

/-- The coefficient of a Laurent power is the sum of the weighted counts at that exponent. -/
theorem weightedLaurentSpecialization_coeff (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ)
    (a : AddMonoidAlgebra (ZMod 2) Λ) (r : ℤ) :
    (weightedLaurentSpecialization w exponent a).coeff r =
      a.coeff.sum fun B n ↦ if exponent B = r then
        ZMod.castHom (dvd_refl 2) K n * ↑(Additive.toMul (w B) : Kˣ) else 0 := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  simp only [Finsupp.sum, map_sum, weightedLaurentSpecialization_single,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- Setting the Laurent variable to one recovers the weighted specialization in the field. -/
theorem evalOne_comp_weightedLaurentSpecialization (w : Λ →+ Additive Kˣ)
    (exponent : Λ →+ ℤ) :
    (LaurentPolynomial.eval₂ (RingHom.id K) 1).comp (weightedLaurentSpecialization w exponent) =
      weightSpecialization w := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro n
    simp [LaurentPolynomial.single_eq_C_mul_T]
  · intro B
    simp [LaurentPolynomial.single_eq_C_mul_T]

end Specialization

section Laurent

variable {K I : Type*} [Field K] (c : SingleObject K[T;T⁻¹] I)

/-- Each contributing class has a nonnegative exponent and the stated integral virtual
dimension. The nullary count requires a positive exponent. -/
@[expose]
def LaurentIndex (degree : I → ℤ) (N : ℤ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → I) (z : I) (r : ℤ), (c.singleCoeff x z).coeff r ≠ 0 →
    0 ≤ r ∧ degree z + N * r = (∑ j, degree (x j)) + 2 - n ∧ (n = 0 → 0 < r)

/-- Integral virtual dimension, nonnegative Maslov index, and positive Maslov index for
nullary contributions, imposed on the individual nonzero class counts. -/
@[expose]
def ClassIndex {Λ : Type*} [AddCommMonoid Λ]
    (counts : SingleObject (AddMonoidAlgebra (ZMod 2) Λ) I)
    (degree : I → ℤ) (maslov : Λ →+ ℤ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → I) (z : I) (B : Λ), (counts.singleCoeff x z).coeff B ≠ 0 →
    0 ≤ maslov B ∧ degree z + maslov B = (∑ j, degree (x j)) + 2 - n ∧
      (n = 0 → 0 < maslov B)

/-- Specializing the relative weights and recording the normalized Maslov index preserves
the integral index bounds. -/
theorem ClassIndex.laurentIndex [CharP K 2] {Λ : Type*} [AddCommMonoid Λ]
    {counts : SingleObject (AddMonoidAlgebra (ZMod 2) Λ) I}
    {degree : I → ℤ} {maslov : Λ →+ ℤ} (h : counts.ClassIndex degree maslov)
    (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ) {N : ℤ} (hN : 0 < N)
    (hmaslov : ∀ B, maslov B = N * exponent B) :
    (counts.map (weightedLaurentSpecialization w exponent)).LaurentIndex degree N := by
  classical
  intro n x z r hz
  obtain ⟨B, hB, hr⟩ : ∃ B, (counts.singleCoeff x z).coeff B ≠ 0 ∧ exponent B = r := by
    by_contra! hh
    apply hz
    rw [singleCoeff_map, weightedLaurentSpecialization_coeff, Finsupp.sum]
    exact Finset.sum_eq_zero fun B hB ↦ ite_eq_right (hh B (Finsupp.mem_support_iff.mp hB))
  obtain ⟨hpos, hdeg, hnull⟩ := h n x z B hB
  rw [hmaslov, hr] at hpos hdeg hnull
  refine ⟨?_, hdeg, fun h0 ↦ ?_⟩
  · exact nonneg_of_mul_nonneg_right hpos hN
  · exact pos_of_mul_pos_right (hnull h0) hN.le

/-- The parity index is the reduction of the integral index when the Maslov period is even. -/
theorem LaurentIndex.respectsParity {c : SingleObject K[T;T⁻¹] I} {degree : I → ℤ} {N : ℤ}
    (h : c.LaurentIndex degree N) (hN : (N : ZMod 2) = 0) :
    c.RespectsParity (fun _ _ i ↦ (degree i : ZMod 2)) := by
  intro n X x z hz
  have hX : X = fun _ ↦ () := funext fun j ↦ Subsingleton.elim _ _
  subst X
  obtain ⟨r, hr⟩ : ∃ r, (c.singleCoeff x z).coeff r ≠ 0 := by
    by_contra! ha
    apply hz
    ext r
    simpa using ha r
  have hi := congrArg (Int.castRingHom (ZMod 2)) (h n x z r hr).2.1
  simp only [map_add, map_sub, map_sum, map_mul] at hi
  change (degree z : ZMod 2) + (N : ZMod 2) * (r : ZMod 2) =
    (∑ j, (degree (x j) : ZMod 2)) + (2 : ZMod 2) - ((n : ℤ) : ZMod 2) at hi
  simpa only [hN, zero_mul, add_zero, add_sub_assoc, Int.cast_natCast] using hi

private theorem coeff_mul_at_lower_bounds (p q : K[T;T⁻¹]) (a b : ℤ)
    (hp : ∀ r < a, p.coeff r = 0) (hq : ∀ r < b, q.coeff r = 0) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  intro r s hr hs hrs
  have hr' := not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hr (hp _ h)
  have hs' := not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hs (hq _ h)
  exact ⟨by omega, by omega⟩

private theorem linear_apply_eq_sum [Fintype I] {R : Type*} [CommRing R]
    (f : (I →₀ R) →ₗ[R] (I →₀ R)) (x : I →₀ R) (z : I) :
    f x z = ∑ i, x i * f (Finsupp.single i 1) z := by
  have hx : (∑ i, x i • Finsupp.single i (1 : R)) = x := by
    classical
    ext i
    simp
  calc
    f x z = f (∑ i, x i • Finsupp.single i 1) z := congrArg (fun y ↦ f y z) hx.symm
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]

/-- In the first possibly nonzero Laurent order of the differential, the arity-two relation
is the Leibniz rule with respect to the constant product. The equality is on the generator
basis and therefore specifies the whole bilinear identity. -/
theorem leadingDifferential_leibniz [Fintype I] [CharP K[T;T⁻¹] 2] (degree : I → ZMod 2)
    (hdegree : c.RespectsParity (fun _ _ ↦ degree)) (hboundary : c.BoundaryIdentity)
    (hcurv : ∀ z, c.singleCoeff ![] z = 0) (r : ℤ)
    (hD : ∀ i z s, s < r → (c.singleCoeff ![i] z).coeff s = 0)
    (hP : ∀ i j z s, s < 0 → (c.singleCoeff ![i, j] z).coeff s = 0)
    (i j z : I) :
    (∑ k, (c.singleCoeff ![i, j] k).coeff 0 * (c.singleCoeff ![k] z).coeff r) =
      (∑ k, (c.singleCoeff ![i] k).coeff r * (c.singleCoeff ![k, j] z).coeff 0) +
      ∑ k, (c.singleCoeff ![j] k).coeff r * (c.singleCoeff ![i, k] z).coeff 0 := by
  classical
  let C := c.singleCategory degree hdegree hboundary hcurv
  let e (k : I) : I →₀ K[T;T⁻¹] := Finsupp.single k 1
  let d : (I →₀ K[T;T⁻¹]) →ₗ[K[T;T⁻¹]] (I →₀ K[T;T⁻¹]) :=
    (c.operations (fun _ _ ↦ degree)).differential () ()
  let m : (I →₀ K[T;T⁻¹]) →ₗ[K[T;T⁻¹]]
      (I →₀ K[T;T⁻¹]) →ₗ[K[T;T⁻¹]] (I →₀ K[T;T⁻¹]) :=
    (c.operations (fun _ _ ↦ degree)).comp () () ()
  have h := C.differential_comp () () () (e i) (e j)
  change d (m (e i) (e j)) = m (d (e i)) (e j) + m (e i) (d (e j)) at h
  have h' := congrArg (fun x : I →₀ K[T;T⁻¹] ↦ (x z).coeff r) h
  change (d (m (e i) (e j)) z).coeff r =
    ((m (d (e i)) (e j) + m (e i) (d (e j))) z).coeff r at h'
  have hFlip := linear_apply_eq_sum (m.flip (e j)) (d (e i)) z
  simp only [LinearMap.flip_apply] at hFlip
  rw [Finsupp.add_apply, linear_apply_eq_sum d, hFlip,
    linear_apply_eq_sum (m (e i))] at h'
  have hd (i z : I) : d (e i) z = c.singleCoeff ![i] z := c.singleDifferential_apply degree i z
  have hm (i j z : I) : m (e i) (e j) z = c.singleCoeff ![i, j] z :=
    c.singleComp_apply degree i j z
  simp only [e] at hd hm h'
  simp only [hd, hm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at h'
  have hLeft (k : I) :
      (c.singleCoeff ![i, j] k * c.singleCoeff ![k] z).coeff r =
        (c.singleCoeff ![i, j] k).coeff 0 * (c.singleCoeff ![k] z).coeff r := by
    simpa only [zero_add] using coeff_mul_at_lower_bounds _ _ 0 r (hP i j k) (hD k z)
  have hRight (a b k l : I) :
      (c.singleCoeff ![a] k * c.singleCoeff ![b, l] z).coeff r =
        (c.singleCoeff ![a] k).coeff r * (c.singleCoeff ![b, l] z).coeff 0 := by
    simpa only [add_zero] using coeff_mul_at_lower_bounds _ _ r 0 (hD a k) (hP b l z)
  simpa only [hLeft, hRight] using h'

end Laurent

section LocalDifferentials

variable {K : Type*} [Field K]

/-- The four perfect-Morse generators of the trine have degrees zero through three. -/
abbrev trinePearlDegree (i : Fin 4) : ℤ := (i : ℕ)

/-- The two perfect-Morse generators of the antidiagonal have degrees zero and two. -/
abbrev antidiagonalPearlDegree (i : Fin 2) : ℤ := 2 * (i : ℕ)

/-- Collapse on the four trine generators. At every positive order the first possibly
nonzero differential is a derivation for the constant product. Its values in degrees zero
and one vanish by degree and the first-differential calculation, and the classical cup
square and cube generate degrees two and three. -/
theorem trineLaurentUnary_eq_zero [CharP K 2] (c : SingleObject K[T;T⁻¹] (Fin 4))
    (hindex : c.LaurentIndex trinePearlDegree 2) (hboundary : c.BoundaryIdentity)
    (hcurv : ∀ z, c.singleCoeff ![] z = 0)
    (hMorse : ∀ i z, (c.singleCoeff ![i] z).coeff 0 = 0)
    (hFirst : (c.singleCoeff ![1] 0).coeff 1 = 0)
    (hSquare : (c.singleCoeff ![1, 1] 2).coeff 0 ≠ 0)
    (hCube : (c.singleCoeff ![1, 2] 3).coeff 0 ≠ 0) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  let D (r : ℤ) (i z : Fin 4) := (c.singleCoeff ![i] z).coeff r
  let P (i j z : Fin 4) := (c.singleCoeff ![i, j] z).coeff 0
  have hneg (i z : Fin 4) (r : ℤ) (hr : r < 0) : D r i z = 0 :=
    not_not.mp fun hn ↦ (not_le_of_gt hr) (hindex 1 ![i] z r hn).1
  have hC (i j k : Fin 4) (hk : (k : ℕ) ≠ (i : ℕ) + (j : ℕ)) : P i j k = 0 := by
    by_contra hn
    have h := (hindex 2 ![i, j] k 0 hn).2.1
    simp [Fin.sum_univ_two, trinePearlDegree] at h
    omega
  have hD (r : ℕ) : ∀ i z, D r i z = 0 := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r = 0
      · subst r
        exact hMorse
      have hlow (i z : Fin 4) (s : ℤ) (hs : s < (r : ℤ)) : D s i z = 0 := by
        by_cases hs' : s < 0
        · exact hneg i z s hs'
        · lift s to ℕ using (by omega)
          exact ih s (by omega) i z
      have hdegree := hindex.respectsParity (by decide : (↑(2 : ℤ) : ZMod 2) = 0)
      have hL (i j z : Fin 4) :
          (∑ k, P i j k * D r k z) =
            (∑ k, D r i k * P k j z) + ∑ k, D r j k * P i k z :=
        c.leadingDifferential_leibniz _ hdegree hboundary hcurv r hlow
          (fun i j z s hs ↦ not_not.mp fun hn ↦ (not_le_of_gt hs) (hindex 2 _ z s hn).1)
          i j z
      have h0 (z : Fin 4) : D r 0 z = 0 := by
        by_contra hn
        have h := (hindex 1 ![0] z r hn).2.1
        simp [trinePearlDegree] at h
        omega
      have h1 (z : Fin 4) : D r 1 z = 0 := by
        by_contra hn
        have h := (hindex 1 ![1] z r hn).2.1
        simp [trinePearlDegree] at h
        have hr1 : r = 1 := by omega
        have hz : z = 0 := Fin.ext (by simpa using (show (z : ℕ) = 0 by omega))
        subst r
        subst z
        exact hn hFirst
      have hpower (i j k : Fin 4) (hk : (k : ℕ) = (i : ℕ) + (j : ℕ))
          (hp : P i j k ≠ 0) (hi : ∀ z, D r i z = 0) (hj : ∀ z, D r j z = 0)
          (z : Fin 4) : D r k z = 0 := by
        have h := hL i j z
        simp only [hi, hj, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [Finset.sum_eq_single k] at h
        · exact (mul_eq_zero.mp h).resolve_left hp
        · intro l _ hl
          rw [hC i j l (fun h' ↦ hl (Fin.ext (h'.trans hk.symm))), zero_mul]
        · simp
      have h2 := hpower 1 1 2 rfl hSquare h1 h1
      have h3 := hpower 1 2 3 rfl hCube h1 h2
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  intro i z
  ext r
  change D r i z = 0
  by_cases hr : r < 0
  · exact hneg i z r hr
  · lift r to ℕ using (by omega)
    exact hD r i z

/-- A shift by `1 - 4r` is impossible between the degrees zero and two of the
antidiagonal, including the classical order `r = 0`. -/
theorem antidiagonalLaurentUnary_eq_zero (c : SingleObject K[T;T⁻¹] (Fin 2))
    (hindex : c.LaurentIndex antidiagonalPearlDegree 4) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  intro i z
  ext r
  by_contra hn
  have h := (hindex 1 ![i] z r (by simpa using hn)).2.1
  simp [antidiagonalPearlDegree] at h
  omega

/-- A positive multiple of four in the nullary index leaves no output in degrees zero
or two on the antidiagonal. -/
theorem antidiagonalLaurentNullary_eq_zero (c : SingleObject K[T;T⁻¹] (Fin 2))
    (hindex : c.LaurentIndex antidiagonalPearlDegree 4) :
    ∀ z, c.singleCoeff ![] z = 0 := by
  intro z
  ext r
  by_contra hn
  obtain ⟨_, h, hpos⟩ := hindex 0 ![] z r (by simpa using hn)
  simp [antidiagonalPearlDegree] at h
  have := hpos rfl
  omega

end LocalDifferentials

section Homology

variable {R I : Type} [CommRing R] [CharP R 2] {degree : I → ZMod 2}
  (C : AInfinityCategory (cochainQuiver (R := R) (fun _ _ : Unit ↦ degree)))

/-- When the unary operation vanishes, the cohomology in parity `p` is freely generated by
the cochain basis in that parity. This applies over both the Laurent ring and the field. -/
def singleHomologyEquiv (h : C.m.differential () () = 0) (p : ZMod 2) :
    (C.homComplex () ()).homology p ≃ₗ[R] ({i // degree i = p} →₀ R) := by
  classical
  let P := C.homComplex () ()
  have hz (a b : ZMod 2) : P.d a b = 0 := by
    by_cases hab : a + 1 = b
    · subst b
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact (C.homComplex_d_apply () () a x).trans (by simp [h])
    · exact P.shape a b hab
  let H := ShortComplex.HomologyData.ofZeros (P.sc p) (hz _ _) (hz _ _)
  exact H.left.homologyIso.toLinearEquiv.trans (Finsupp.supportedEquivFinsupp _)

end Homology

end JainFirst.FloerCountData
