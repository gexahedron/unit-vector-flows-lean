module

public import JainFirst.Pairwise.ParityMarkedCounts
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Basic

/-!
# Direct dual-number weights for parity-marked counts

A term of weight `a` and Boolean mark `p` receives the dual number
`a + ε * (if p then a else 0)`. In characteristic two these weights
multiply when the marks add by XOR. An invariant mark therefore preserves
involution cancellation of a finite potential. Projecting an ordinary
dual-number boundary identity gives square zero for the unmarked count
and commutation with the odd count. No Laurent coefficient ring is used.
-/

@[expose] public noncomputable section

open scoped BigOperators
open TrivSqZeroExt

namespace JainFirst.Pairwise.ParityDualCounts

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [Ring R]

/-- The literal dual-number weight determined by an ordinary weight and a mark. -/
def weight (a : R) (p : Bool) : DualNumber R := ⟨a, if p then a else 0⟩

@[simp] theorem weight_fst (a : R) (p : Bool) : (weight a p).fst = a := rfl

@[simp] theorem weight_snd (a : R) (p : Bool) :
    (weight a p).snd = if p then a else 0 := rfl

/-- This is the ordinary weight multiplied by `1 + ε` precisely for odd mark. -/
theorem weight_eq_mul (a : R) (p : Bool) :
    weight a p = inl a * (1 + if p then DualNumber.eps else 0) := by
  cases p <;> ext <;> simp [weight]

/-- The same finite gluing rule as for ordinary weights; parity adds by XOR. -/
theorem weight_mul [CharP R 2] (a b : R) (p q : Bool) :
    weight (a * b) (Bool.xor p q) = weight a p * weight b q := by
  apply TrivSqZeroExt.ext
  · simp
  · simp only [DualNumber.snd_mul, weight_fst, weight_snd]
    cases p <;> cases q <;> simp [CharTwo.add_self_eq_zero]

/-- Equal weights with the same mark cancel in both coefficients. -/
theorem weight_pair_cancel [CharP R 2] (a : R) (p : Bool) :
    weight a p + weight a p = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

/-- Equal local arc weights with opposite marks retain exactly one odd term. -/
theorem weight_opposite_pair [CharP R 2] (a : R) (p : Bool) :
    weight a p + weight a (!p) = (⟨0, a⟩ : DualNumber R) := by
  apply TrivSqZeroExt.ext
  · simp [CharTwo.add_self_eq_zero]
  · exact ParityMarkedCounts.local_pair_mark a p

variable {ι : Type*}

/-- The ordinary finite weighted count with coefficients in the dual numbers. -/
def count [Fintype ι] (a : ι → R) (p : ι → Bool) : DualNumber R :=
  ∑ i, weight (a i) (p i)

@[simp] theorem count_fst [Fintype ι] (a : ι → R) (p : ι → Bool) :
    (count a p).fst = ∑ i, a i := by
  simp [count, fst_sum]

@[simp] theorem count_snd [Fintype ι] (a : ι → R) (p : ι → Bool) :
    (count a p).snd = ParityMarkedCounts.oddPart a p := by
  simp [count, snd_sum, ParityMarkedCounts.oddPart]

/-- Both coefficients are the original finite counts on the unchanged carrier. -/
theorem count_eq [Fintype ι] (a : ι → R) (p : ι → Bool) :
    count a p = (⟨∑ i, a i, ParityMarkedCounts.oddPart a p⟩ : DualNumber R) := by
  ext <;> simp

/-- A free involution preserving ordinary weights and parity kills the
entire dual-number potential on any finite invariant support. -/
theorem sum_weight_eq_zero_of_involution [CharP R 2]
    (s : Finset ι) (r : ι → ι) (a : ι → R) (p : ι → Bool)
    (hmem : ∀ i ∈ s, r i ∈ s) (hinv : ∀ i ∈ s, r (r i) = i)
    (hfree : ∀ i ∈ s, r i ≠ i)
    (ha : ∀ i ∈ s, a (r i) = a i) (hp : ∀ i ∈ s, p (r i) = p i) :
    ∑ i ∈ s, weight (a i) (p i) = 0 := by
  apply Finset.sum_involution (fun i _ ↦ r i)
  · intro i hi
    rw [ha i hi, hp i hi]
    exact weight_pair_cancel _ _
  · intro i hi _
    exact hfree i hi
  · exact hmem
  · exact hinv

/-- The finite-type form for a complete finite disc-class carrier. -/
theorem count_eq_zero_of_involution [CharP R 2] [Fintype ι]
    (r : ι → ι) (a : ι → R) (p : ι → Bool)
    (hinv : Function.Involutive r) (hfree : ∀ i, r i ≠ i)
    (ha : ∀ i, a (r i) = a i) (hp : ∀ i, p (r i) = p i) :
    count a p = 0 :=
  sum_weight_eq_zero_of_involution Finset.univ r a p
    (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ hinv i)
    (fun i _ ↦ hfree i) (fun i _ ↦ ha i) (fun i _ ↦ hp i)

/-- The algebraic consequence of square zero holds also for noncommutative
coefficient rings, in particular endomorphism rings. -/
theorem square_and_commute_of_square_zero [CharP R 2] (A : DualNumber R)
    (h : A * A = 0) : A.fst * A.fst = 0 ∧ A.fst * A.snd = A.snd * A.fst := by
  have h₀ := congrArg (fun z : DualNumber R ↦ z.fst) h
  have h₁ := congrArg (fun z : DualNumber R ↦ z.snd) h
  simp only [fst_mul, fst_zero] at h₀
  simp only [DualNumber.snd_mul, snd_zero] at h₁
  refine ⟨h₀, ?_⟩
  simpa only [CharTwo.neg_eq] using add_eq_zero_iff_eq_neg.mp h₁

variable {X : Type*} [Fintype X]

/-- The unmarked matrix of a dual-number count. -/
def constantMatrix (A : Matrix X X (DualNumber R)) : Matrix X X R :=
  fun i j ↦ (A i j).fst

/-- The odd-count matrix of that same count. -/
def oddMatrix (A : Matrix X X (DualNumber R)) : Matrix X X R :=
  fun i j ↦ (A i j).snd

/-- Taking the constant coefficient preserves matrix multiplication. -/
theorem constantMatrix_mul (A B : Matrix X X (DualNumber R)) :
    constantMatrix (A * B) = constantMatrix A * constantMatrix B := by
  ext i j
  simp only [constantMatrix, Matrix.mul_apply, fst_sum, fst_mul]

/-- The odd coefficient obeys the dual-number product rule. -/
theorem oddMatrix_mul (A B : Matrix X X (DualNumber R)) :
    oddMatrix (A * B) = constantMatrix A * oddMatrix B + oddMatrix A * constantMatrix B := by
  ext i j
  simp only [constantMatrix, oddMatrix, Matrix.mul_apply, Matrix.add_apply,
    snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]

/-- An ordinary square-zero boundary identity over dual numbers gives
`D² = 0` and `DQ = QD` for the actual unmarked and odd-count matrices. -/
theorem matrix_square_and_commute_of_square_zero [CharP R 2]
    (A : Matrix X X (DualNumber R)) (h : A * A = 0) :
    constantMatrix A * constantMatrix A = 0 ∧
      constantMatrix A * oddMatrix A = oddMatrix A * constantMatrix A := by
  have h₀ : constantMatrix (A * A) = 0 := by rw [h]; rfl
  have h₁ : oddMatrix (A * A) = 0 := by rw [h]; rfl
  rw [constantMatrix_mul] at h₀
  rw [oddMatrix_mul] at h₁
  refine ⟨h₀, ?_⟩
  ext i j
  have hij := congrArg (fun M : Matrix X X R ↦ M i j)
    (add_eq_zero_iff_eq_neg.mp h₁)
  simpa only [Matrix.neg_apply, CharTwo.neg_eq] using hij

/-- It suffices to establish the ordinary curved boundary identity and
the cancellation of its dual-number potential. -/
theorem matrix_square_and_commute_of_curved_square [CharP R 2] [DecidableEq X]
    (A : Matrix X X (DualNumber R)) (W : DualNumber R) (hW : W = 0)
    (h : A * A = Matrix.scalar X W) :
    constantMatrix A * constantMatrix A = 0 ∧
      constantMatrix A * oddMatrix A = oddMatrix A * constantMatrix A := by
  apply matrix_square_and_commute_of_square_zero A
  simpa only [hW, map_zero] using h

end JainFirst.Pairwise.ParityDualCounts
