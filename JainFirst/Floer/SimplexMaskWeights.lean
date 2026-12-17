module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option

/-! Smooth simplex weights from arbitrary overlapping masks valued in the unit interval. -/

open Function Set
open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.Floer

/-- The first mask receives its own weight; the remaining masks share its unassigned complement. -/
private def prefixMaskWeight : {n : ℕ} → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, i => Fin.elim0 i
  | _ + 1, a, i => Fin.cases (a 0) (fun j ↦ (1 - a 0) * prefixMaskWeight (a ∘ Fin.succ) j) i

private def maskRemainder : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, a => (1 - a 0) * maskRemainder (a ∘ Fin.succ)

@[simp] private theorem prefixMaskWeight_zero {n : ℕ} (a : Fin (n + 1) → ℝ) :
    prefixMaskWeight a 0 = a 0 := rfl

@[simp] private theorem prefixMaskWeight_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin n) :
    prefixMaskWeight a j.succ = (1 - a 0) * prefixMaskWeight (a ∘ Fin.succ) j := rfl

private theorem prefixMaskWeight_mass {n : ℕ} (a : Fin n → ℝ) :
    maskRemainder a + ∑ i, prefixMaskWeight a i = 1 := by
  induction n with
  | zero => simp [maskRemainder]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [prefixMaskWeight_zero, prefixMaskWeight_succ, maskRemainder, ← Finset.mul_sum]
    linear_combination (1 - a 0) * ih (a ∘ Fin.succ)

private theorem maskRemainder_nonneg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≤ 1) :
    0 ≤ maskRemainder a := by
  induction n with
  | zero => simp [maskRemainder]
  | succ n ih =>
    exact mul_nonneg (sub_nonneg.mpr (ha 0)) (ih (a ∘ Fin.succ) fun i ↦ ha i.succ)

private theorem prefixMaskWeight_nonneg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ 1) (i : Fin n) : 0 ≤ prefixMaskWeight a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ha 0
    | succ i =>
      exact mul_nonneg (sub_nonneg.mpr (ha' 0))
        (ih (a ∘ Fin.succ) (fun j ↦ ha j.succ) (fun j ↦ ha' j.succ) i)

private theorem prefixMaskWeight_eq_of_disjoint {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i j, i ≠ j → a i ≠ 0 → a j = 0) (i : Fin n) : prefixMaskWeight a i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hTail := ih (a ∘ Fin.succ) (fun j k hjk ↦ ha j.succ k.succ (fun h ↦ hjk (Fin.succ_injective _ h))) i
      rw [prefixMaskWeight_succ, hTail]
      change (1 - a 0) * a i.succ = a i.succ
      by_cases hi : a i.succ = 0
      · simp [hi]
      · rw [ha i.succ 0 i.succ_ne_zero hi, sub_zero, one_mul]

/-- These weights form a simplex for arbitrary unit-interval masks, using a fixed finite indexing.
The `none` entry receives the mass not assigned by the masks. -/
def simplexMaskWeight {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : Option ι) : ℝ :=
  let e := Fintype.equivFin ι
  i.elim (maskRemainder (a ∘ e.symm)) (fun j ↦ prefixMaskWeight (a ∘ e.symm) (e j))

theorem simplexMaskWeight_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) : ∑ i, simplexMaskWeight a i = 1 := by
  let e := Fintype.equivFin ι
  rw [Fintype.sum_option]
  change maskRemainder (a ∘ e.symm) + ∑ i, prefixMaskWeight (a ∘ e.symm) (e i) = 1
  rw [e.sum_comp]
  exact prefixMaskWeight_mass _

theorem simplexMaskWeight_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (i : Option ι) : 0 ≤ simplexMaskWeight a i := by
  cases i with
  | none => exact maskRemainder_nonneg _ (fun i ↦ ha' _)
  | some i => exact prefixMaskWeight_nonneg _ (fun j ↦ ha _) (fun j ↦ ha' _) _

/-- Disjoint masks use their original weights exactly. -/
theorem simplexMaskWeight_eq_of_disjoint {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i j, i ≠ j → a i ≠ 0 → a j = 0) (i : Option ι) :
    simplexMaskWeight a i = i.elim (1 - ∑ j, a j) a := by
  let e := Fintype.equivFin ι
  have hSome (j : ι) : simplexMaskWeight a (some j) = a j := by
    unfold simplexMaskWeight
    simp only [Option.elim_some]
    rw [prefixMaskWeight_eq_of_disjoint (a ∘ e.symm) (fun j k h ↦
      ha (e.symm j) (e.symm k) (e.symm.injective.ne h))]
    exact congrArg a (e.symm_apply_apply j)
  cases i with
  | some j => exact hSome j
  | none =>
    have h := simplexMaskWeight_sum a
    rw [Fintype.sum_option] at h
    simp only [hSome] at h
    change simplexMaskWeight a none = 1 - ∑ j, a j
    linarith

section Smooth

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {x : A}

private theorem maskRemainder_contDiffAt {n : ℕ} (a : A → Fin n → ℝ)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x) :
    ContDiffAt ℝ ∞ (fun y ↦ maskRemainder (a y)) x := by
  induction n with
  | zero => exact contDiffAt_const
  | succ n ih =>
    exact (contDiffAt_const.sub (ha 0)).mul (ih (fun y i ↦ a y i.succ) (fun i ↦ ha i.succ))

private theorem prefixMaskWeight_contDiffAt {n : ℕ} (a : A → Fin n → ℝ)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ prefixMaskWeight (a y) i) x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ha 0
    | succ i => exact (contDiffAt_const.sub (ha 0)).mul (ih (fun y j ↦ a y j.succ) (fun j ↦ ha j.succ) i)

/-- The weights are smooth even at mask overlaps. -/
theorem simplexMaskWeight_contDiffAt {ι : Type*} [Fintype ι] (a : A → ι → ℝ)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x) (i : Option ι) :
    ContDiffAt ℝ ∞ (fun y ↦ simplexMaskWeight (a y) i) x := by
  cases i with
  | none => exact maskRemainder_contDiffAt _ (fun i ↦ ha _)
  | some i => exact prefixMaskWeight_contDiffAt _ (fun j ↦ ha _) _

end Smooth
end JainFirst.Floer

