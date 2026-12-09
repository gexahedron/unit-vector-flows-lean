module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Factorwise (tensor) splitting in matrix form

The selected torus chords are indexed by `ι → Bool` (`ι = Dart E`, two corners per factor),
and strips, the mixed matrix factorization and its endomorphisms all split over the factors.
This file provides the matrix calculus for that splitting, with no geometry:

* `piKron A`, the matrix on `ι → α` with entries `∏ i, A i (y i) (x i)` (iterated Kronecker
  product), multiplicative and unital;
* `localOp i A`, the operator acting by `A` on factor `i` and trivially elsewhere;
* the commutator rule `localOp i Δ * piKron B ± piKron B * localOp i Δ =
  piKron (update B i (Δ * B i ± B i * Δ))`;
* in characteristic two, `(∑ i, localOp i (Δ i))² = ∑ i, localOp i (Δ i * Δ i)`, so a sum of
  factor differentials with `Δ i * Δ i = w i • 1` squares to `(∑ i, w i) • 1`;
* the rank-two Koszul factor: for `Δ = [[0, t u], [t u', 0]]` (`false` = even corner) the
  basis `1, ε = [[0, u], [u', 0]], N = diag(1,0), O = u'⁻¹ E_{false,true}` satisfies
  `Δ N + N Δ = t ε`, `Δ O + O Δ = t 1`, `Δ ε + ε Δ = 0`, `Δ 1 + 1 Δ = 0` in characteristic two.

These are the shared algebraic inputs of the M2 (`dq`) and M4 (mixed MF, `End` complex)
torus computations; see `research/agents/gate7/STATE.md`.
-/

@[expose] public section

open Matrix Finset Function

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

variable {ι α R : Type*} [Fintype ι] [CommRing R]

/-- The iterated Kronecker product of a family of square matrices. -/
def piKron (A : ι → Matrix α α R) : Matrix (ι → α) (ι → α) R :=
  fun y x ↦ ∏ i, A i (y i) (x i)

theorem piKron_apply (A : ι → Matrix α α R) (y x : ι → α) :
    piKron A y x = ∏ i, A i (y i) (x i) := rfl

section Mul

variable [Fintype α]

/-- The Kronecker product is multiplicative. -/
theorem piKron_mul [DecidableEq ι] (A B : ι → Matrix α α R) :
    piKron A * piKron B = piKron fun i ↦ A i * B i := by
  ext y x
  simp only [Matrix.mul_apply, piKron_apply]
  rw [Fintype.prod_sum (fun i (z : α) ↦ A i (y i) z * B i z (x i))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

end Mul

variable [DecidableEq α]

/-- The Kronecker product of identities is the identity. -/
theorem piKron_one : piKron (fun _ : ι ↦ (1 : Matrix α α R)) = 1 := by
  ext y x
  simp only [piKron_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Inverse factors give inverse Kronecker products. -/
theorem piKron_mul_eq_one [DecidableEq ι] [Fintype α] {A B : ι → Matrix α α R} (h : ∀ i, A i * B i = 1) :
    piKron A * piKron B = 1 := by
  rw [piKron_mul]
  simp only [h]
  exact piKron_one

variable [DecidableEq ι]

omit [DecidableEq α] in
/-- One factor of a Kronecker product, read off. -/
theorem piKron_update_apply (B : ι → Matrix α α R) (i : ι) (X : Matrix α α R) (y x : ι → α) :
    piKron (update B i X) y x = X (y i) (x i) * ∏ j ∈ univ.erase i, B j (y j) (x j) := by
  rw [piKron_apply, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

omit [DecidableEq α] in
/-- The Kronecker product is additive in each factor. -/
theorem piKron_update_add (B : ι → Matrix α α R) (i : ι) (X Y : Matrix α α R) :
    piKron (update B i X) + piKron (update B i Y) = piKron (update B i (X + Y)) := by
  ext y x
  rw [Matrix.add_apply, piKron_update_apply, piKron_update_apply, piKron_update_apply,
    Matrix.add_apply, add_mul]

omit [DecidableEq α] in
/-- The Kronecker product is homogeneous in each factor. -/
theorem piKron_update_smul (B : ι → Matrix α α R) (i : ι) (c : R) (X : Matrix α α R) :
    c • piKron (update B i X) = piKron (update B i (c • X)) := by
  ext y x
  rw [Matrix.smul_apply, piKron_update_apply, piKron_update_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The operator acting by `A` on the factor `i` and as the identity on the others. -/
def localOp (i : ι) (A : Matrix α α R) : Matrix (ι → α) (ι → α) R :=
  piKron (update (fun _ ↦ 1) i A)

variable [Fintype α]

theorem localOp_mul_piKron (i : ι) (A : Matrix α α R) (B : ι → Matrix α α R) :
    localOp i A * piKron B = piKron (update B i (A * B i)) := by
  rw [localOp, piKron_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

theorem piKron_mul_localOp (i : ι) (A : Matrix α α R) (B : ι → Matrix α α R) :
    piKron B * localOp i A = piKron (update B i (B i * A)) := by
  rw [localOp, piKron_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

/-- **Commutator rule.** A sum of factor operators acts on a Kronecker product factorwise:
`δ B + B δ = ∑ i, B ⊗ (Δ i B i + B i Δ i)` (in characteristic two this is the `End`
differential; no sign enters). -/
theorem sum_localOp_anticomm (Δ : ι → Matrix α α R) (B : ι → Matrix α α R) :
    (∑ i, localOp i (Δ i)) * piKron B + piKron B * ∑ i, localOp i (Δ i) =
      ∑ i, piKron (update B i (Δ i * B i + B i * Δ i)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localOp_mul_piKron, piKron_mul_localOp, piKron_update_add]

/-- Factor operators on different factors commute. -/
theorem localOp_mul_localOp_comm {i j : ι} (hij : i ≠ j) (A B : Matrix α α R) :
    localOp i A * localOp j B = localOp j B * localOp i A := by
  simp only [localOp, piKron_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki
    simp [update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [update_of_ne hki]
    · simp [update_of_ne hki, update_of_ne hkj]

theorem localOp_mul_localOp_self (i : ι) (A B : Matrix α α R) :
    localOp i A * localOp i B = localOp i (A * B) := by
  simp only [localOp, piKron_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [update_of_ne hk]

omit [Fintype α] in
theorem localOp_smul_one (i : ι) (c : R) :
    localOp i (c • (1 : Matrix α α R)) = c • (1 : Matrix (ι → α) (ι → α) R) := by
  rw [localOp, ← piKron_update_smul,
    show update (fun _ : ι ↦ (1 : Matrix α α R)) i 1 = fun _ ↦ 1 from update_eq_self i _,
    piKron_one]

section CharTwo

variable [CharP R 2]

omit [DecidableEq ι] in
/-- In characteristic two every matrix is its own negative. -/
theorem matrix_add_self_eq_zero {m n : Type*} (x : Matrix m n R) : x + x = 0 := by
  ext i j
  rw [Matrix.add_apply, CharTwo.add_self_eq_zero, Matrix.zero_apply]

omit [DecidableEq α] [Fintype α] in
/-- A symmetric double sum in characteristic two is its diagonal. -/
theorem sum_sum_eq_diag_of_symm (f : ι → ι → Matrix (ι → α) (ι → α) R)
    (hf : ∀ i j, i ≠ j → f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  have hoff : ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p ↦ p.1 ≠ p.2), f p.1 p.2 = 0 := by
    refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [hf p.1 p.2 (Finset.mem_filter.mp hp).2]
      exact matrix_add_self_eq_zero _
    · intro p hp _ heq
      exact (Finset.mem_filter.mp hp).2 (congrArg Prod.fst heq).symm
    · intro p hp
      exact Finset.mem_filter.mpr ⟨mem_univ _, fun h ↦ (Finset.mem_filter.mp hp).2 h.symm⟩
    · intro p _
      rfl
  have hdiag : ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p ↦ ¬ p.1 ≠ p.2), f p.1 p.2 =
      ∑ i, f i i := by
    refine Finset.sum_nbij' (fun p ↦ p.1) (fun i ↦ (i, i)) (fun _ _ ↦ mem_univ _)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, not_not.mpr rfl⟩) ?_ (fun _ _ ↦ rfl) ?_
    · intro p hp
      exact Prod.ext rfl (not_not.mp (Finset.mem_filter.mp hp).2)
    · intro p hp
      rw [← not_not.mp (Finset.mem_filter.mp hp).2]
  rw [← Finset.sum_product' (f := f), Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : ι × ι ↦ p.1 ≠ p.2), hoff, zero_add,
    hdiag]

/-- **Square law for factorwise differentials (characteristic two).** -/
theorem sum_localOp_sq (Δ : ι → Matrix α α R) :
    (∑ i, localOp i (Δ i)) * (∑ i, localOp i (Δ i)) = ∑ i, localOp i (Δ i * Δ i) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sum_sum_eq_diag_of_symm (fun i j ↦ localOp i (Δ i) * localOp j (Δ j))
    (fun i j h ↦ localOp_mul_localOp_comm h _ _)]
  simp only [localOp_mul_localOp_self]

/-- A sum of factor differentials with `Δ i * Δ i = w i • 1` squares to `(∑ i, w i) • 1`:
the matrix-factorization law of the factorwise model. -/
theorem sum_localOp_sq_eq_smul (Δ : ι → Matrix α α R) (w : ι → R)
    (hw : ∀ i, Δ i * Δ i = w i • (1 : Matrix α α R)) :
    (∑ i, localOp i (Δ i)) * (∑ i, localOp i (Δ i)) =
      (∑ i, w i) • (1 : Matrix (ι → α) (ι → α) R) := by
  rw [sum_localOp_sq, Finset.sum_smul]
  simp only [hw, localOp_smul_one]

end CharTwo

section KoszulFactor

/-! The rank-two Koszul factor, `false` = even corner, `true` = odd corner. -/

variable (t u u' : R)

/-- The factor differential `e_true ↦ t u e_false`, `e_false ↦ t u' e_true`. -/
def koszulFactor : Matrix Bool Bool R :=
  Matrix.of fun y x ↦ if y = x then 0 else if y = false then t * u else t * u'

/-- The odd endomorphism class generator `ε = [[0, u], [u', 0]]`. -/
def koszulOdd : Matrix Bool Bool R :=
  Matrix.of fun y x ↦ if y = x then 0 else if y = false then u else u'

/-- The even null-homotopy carrier `N = diag(1, 0)`. -/
def koszulNull : Matrix Bool Bool R :=
  Matrix.of fun y x ↦ if y = false ∧ x = false then 1 else 0

/-- The odd null-homotopy carrier `O = c E_{false,true}` (`c = u'⁻¹` in applications). -/
def koszulNullOdd (c : R) : Matrix Bool Bool R :=
  Matrix.of fun y x ↦ if y = false ∧ x = true then c else 0

variable [CharP R 2]

omit [CharP R 2] in
theorem koszulFactor_sq : koszulFactor t u u' * koszulFactor t u u' =
    (t * u * (t * u')) • (1 : Matrix Bool Bool R) := by
  ext y x
  cases y <;> cases x <;> simp [koszulFactor, Matrix.mul_apply]
  ring

theorem koszulFactor_anticomm_one :
    koszulFactor t u u' * 1 + 1 * koszulFactor t u u' = 0 := by
  rw [Matrix.mul_one, Matrix.one_mul]
  exact matrix_add_self_eq_zero _

theorem koszulFactor_anticomm_odd :
    koszulFactor t u u' * koszulOdd u u' + koszulOdd u u' * koszulFactor t u u' = 0 := by
  ext y x
  cases y <;> cases x <;>
    simp [koszulFactor, koszulOdd, Matrix.mul_apply] <;>
    linear_combination (t * u * u') * CharTwo.two_eq_zero (R := R)

omit [CharP R 2] in
theorem koszulFactor_anticomm_null :
    koszulFactor t u u' * koszulNull + koszulNull * koszulFactor t u u' =
      t • koszulOdd u u' := by
  ext y x
  cases y <;> cases x <;>
    simp [koszulFactor, koszulOdd, koszulNull, Matrix.mul_apply]

omit [CharP R 2] in
theorem koszulFactor_anticomm_nullOdd (c : R) (hc : c * u' = 1) :
    koszulFactor t u u' * koszulNullOdd c + koszulNullOdd c * koszulFactor t u u' =
      t • (1 : Matrix Bool Bool R) := by
  ext y x
  cases y <;> cases x <;>
    simp [koszulFactor, koszulNullOdd, Matrix.mul_apply] <;>
    linear_combination t * hc

end KoszulFactor

end JainFirst.Unconditional.Torus
