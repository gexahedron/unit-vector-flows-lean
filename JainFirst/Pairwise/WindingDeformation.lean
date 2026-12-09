module

public import JainFirst.Pairwise.ParityMarkedCounts
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.CharP

/-! A first-order specialization of ordinary Laurent-weighted counts.
Evaluating the monodromy variable at `1 + ε`, with `ε² = 0`, extracts
the winding-parity count in characteristic two. The ordinary curved-square
identity therefore implies the marked commutation relation, without a
separate hypothesis about a parity-selected compactification. -/

@[expose] public noncomputable section

open scoped BigOperators LaurentPolynomial
open TrivSqZeroExt

namespace JainFirst.Pairwise.WindingDeformation

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R]

/-- The first-order unit with constant term one and linear term one. -/
def monodromyUnit : (DualNumber R)ˣ where
  val := ⟨1,1⟩
  inv := ⟨1,-1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- All integer powers of the monodromy unit, including negative powers. -/
theorem monodromyUnit_zpow (n : ℤ) :
    ((monodromyUnit : (DualNumber R)ˣ)^n).val=⟨1,(n : R)⟩ := by
  have hp (k : ℕ) : ((monodromyUnit : (DualNumber R)ˣ)^k).val=⟨1,(k : R)⟩ := by
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ,Units.val_mul,ih]
      ext <;> simp [monodromyUnit,Nat.cast_add,add_comm]
  have hm (k : ℕ) : (((monodromyUnit : (DualNumber R)ˣ)⁻¹)^k).val=⟨1,-(k : R)⟩ := by
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ,Units.val_mul,ih]
      ext <;> simp [monodromyUnit,Nat.cast_add,add_comm]
  cases n with
  | ofNat k =>
    change ((monodromyUnit : (DualNumber R)ˣ)^(k : ℤ)).val=⟨1,((k : ℤ) : R)⟩
    simpa only [zpow_natCast,Int.cast_natCast] using hp k
  | negSucc k =>
    simpa only [zpow_negSucc,← inv_pow,Int.cast_negSucc] using hm (k+1)

/-- Evaluation of a Laurent polynomial at the first-order monodromy. -/
def firstJet : R[T;T⁻¹] →+* DualNumber R :=
  LaurentPolynomial.eval₂ (algebraMap R (DualNumber R)) monodromyUnit

@[simp] theorem firstJet_monomial (a : R) (n : ℤ) :
    firstJet (LaurentPolynomial.C a * LaurentPolynomial.T n)=⟨a,a*(n : R)⟩ := by
  rw [firstJet,LaurentPolynomial.eval₂_C_mul_T,monodromyUnit_zpow]
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- The finite ordinary count with an integer winding on each term. -/
def windingCount {ι : Type*} [Fintype ι] (a : ι → R) (n : ι → ℤ) : R[T;T⁻¹] :=
  ∑ i, LaurentPolynomial.C (a i) * LaurentPolynomial.T (n i)

@[simp] theorem firstJet_windingCount_fst {ι : Type*} [Fintype ι]
    (a : ι → R) (n : ι → ℤ) :
    (firstJet (windingCount a n)).fst=∑ i, a i := by
  simp [windingCount, map_sum, fst_sum]

@[simp] theorem firstJet_windingCount_snd {ι : Type*} [Fintype ι]
    (a : ι → R) (n : ι → ℤ) :
    (firstJet (windingCount a n)).snd=∑ i, a i*(n i : R) := by
  simp [windingCount, map_sum, snd_sum]

/-- The integral winding reduces to its ordinary Boolean parity in
every characteristic-two coefficient ring. -/
theorem intCast_eq_parity [CharP R 2] (n : ℤ) :
    (n : R)=if (n : ZMod 2)=1 then 1 else 0 := by
  let f : ZMod 2 →+* R := ZMod.castHom (dvd_refl 2) R
  have hf (z : ZMod 2) : f z=if z=1 then 1 else 0 := by
    fin_cases z <;> simp [f]
  simpa only [map_intCast] using hf (n : ZMod 2)

/-- The linear coefficient is exactly the finite odd-winding count. -/
theorem firstJet_windingCount_odd [CharP R 2] {ι : Type*} [Fintype ι]
    (a : ι → R) (n : ι → ℤ) :
    (firstJet (windingCount a n)).snd=
      ParityMarkedCounts.oddPart a (fun i ↦ decide ((n i : ZMod 2)=1)) := by
  rw [firstJet_windingCount_snd]
  unfold ParityMarkedCounts.oddPart
  apply Finset.sum_congr rfl
  intro i _
  rw [intCast_eq_parity]
  split_ifs <;> simp_all

variable {X : Type*} [Fintype X]

/-- Constant term of a finite matrix after first-order specialization. -/
def constantMatrix (A : Matrix X X R[T;T⁻¹]) : Matrix X X R :=
  fun i j ↦ (firstJet (A i j)).fst

/-- Linear term of that same matrix. -/
def linearMatrix (A : Matrix X X R[T;T⁻¹]) : Matrix X X R :=
  fun i j ↦ (firstJet (A i j)).snd

/-- First-order specialization obeys the matrix product rule. -/
theorem linearMatrix_mul (A B : Matrix X X R[T;T⁻¹]) :
    linearMatrix (A*B)=constantMatrix A*linearMatrix B + linearMatrix A*constantMatrix B := by
  ext i j
  simp only [linearMatrix,constantMatrix,Matrix.mul_apply,Matrix.add_apply,
    map_sum,map_mul,snd_sum,DualNumber.snd_mul,Finset.sum_add_distrib]

/-- The constant term preserves matrix multiplication. -/
theorem constantMatrix_mul (A B : Matrix X X R[T;T⁻¹]) :
    constantMatrix (A*B)=constantMatrix A*constantMatrix B := by
  ext i j
  simp only [constantMatrix,Matrix.mul_apply,map_sum,map_mul,fst_sum,fst_mul]

/-- Equal background weights on opposite integral windings have zero
first-order specialization in characteristic two. No disc classification
or computation of an individual disc count is needed. -/
theorem firstJet_reciprocal_pair [CharP R 2] (a : R) (n : ℤ) :
    firstJet (LaurentPolynomial.C a *
      (LaurentPolynomial.T n+LaurentPolynomial.T (-n)))=0 := by
  rw [mul_add,map_add,firstJet_monomial,firstJet_monomial]
  ext <;> simp [CharTwo.add_self_eq_zero]

/-- A fixed-point-free involution of the finite disc-class support,
preserving weights and reversing integral winding, annihilates both
coefficients of the first-order potential. -/
theorem firstJet_windingCount_involution [CharP R 2]
    {ι : Type*} [Fintype ι] (a : ι → R) (n : ι → ℤ) (r : ι → ι)
    (hr : Function.Involutive r) (hfree : ∀ i, r i ≠ i)
    (ha : ∀ i, a (r i)=a i) (hn : ∀ i, n (r i)= -n i) :
    firstJet (windingCount a n)=0 := by
  rw [windingCount,map_sum]
  apply Finset.sum_involution (fun i _ ↦ r i)
  · intro i _
    rw [firstJet_monomial,firstJet_monomial,ha i,hn i]
    ext <;> simp [CharTwo.add_self_eq_zero]
  · intro i _ _
    exact hfree i
  · intro i _
    exact Finset.mem_univ _
  · intro i _
    exact hr i

/-- The ordinary Laurent-valued curved-square identity implies both
square zero at monodromy one and commutation with the winding-parity count.
No marked boundary identity is an input. -/
theorem square_and_commute_of_curved_square [CharP R 2]
    [DecidableEq X]
    (A : Matrix X X R[T;T⁻¹]) (W : R[T;T⁻¹]) (hW : firstJet W=0)
    (h : A*A=Matrix.scalar X W) :
    constantMatrix A*constantMatrix A=0 ∧
      constantMatrix A*linearMatrix A=linearMatrix A*constantMatrix A := by
  have hzero : constantMatrix (A*A)=0 ∧ linearMatrix (A*A)=0 := by
    rw [h]
    constructor <;> ext i j <;> by_cases he : i=j <;>
      simp [constantMatrix,linearMatrix,Matrix.scalar,Matrix.diagonal,he,
        hW]
  rw [constantMatrix_mul] at hzero
  refine ⟨hzero.1,?_⟩
  rw [linearMatrix_mul] at hzero
  have hn := add_eq_zero_iff_eq_neg.mp hzero.2
  ext i j
  have hij := congrArg (fun M : Matrix X X R ↦ M i j) hn
  simpa only [Matrix.neg_apply,CharTwo.neg_eq] using hij

/-- An ordinary curved-square identity proved after an injective change
of coefficient ring already holds for the finite Laurent matrix itself.
In particular one may apply the ordinary theory over a fraction field. -/
theorem curved_square_of_injective_map [DecidableEq X]
    {S : Type*} [CommRing S] (f : R[T;T⁻¹] →+* S) (hf : Function.Injective f)
    (A : Matrix X X R[T;T⁻¹]) (W : R[T;T⁻¹])
    (h : (A.map f)*(A.map f)=Matrix.scalar X (f W)) :
    A*A=Matrix.scalar X W := by
  apply Matrix.ext
  intro i j
  apply hf
  have hij := congrArg (fun M : Matrix X X S ↦ M i j) h
  change (∑ k, f (A i k)*f (A k j))=(if i=j then f W else 0) at hij
  change f (∑ k, A i k*A k j)=f (if i=j then W else 0)
  simpa only [map_sum,map_mul,apply_ite,map_zero] using hij

/-- The first-order identity can therefore be obtained directly from the
ordinary curved-square identity over any containing coefficient field. -/
theorem square_and_commute_of_injective_curved_square [CharP R 2] [DecidableEq X]
    {S : Type*} [CommRing S] (f : R[T;T⁻¹] →+* S) (hf : Function.Injective f)
    (A : Matrix X X R[T;T⁻¹]) (W : R[T;T⁻¹]) (hW : firstJet W=0)
    (h : (A.map f)*(A.map f)=Matrix.scalar X (f W)) :
    constantMatrix A*constantMatrix A=0 ∧
      constantMatrix A*linearMatrix A=linearMatrix A*constantMatrix A :=
  square_and_commute_of_curved_square A W hW (curved_square_of_injective_map f hf A W h)

end JainFirst.Pairwise.WindingDeformation
