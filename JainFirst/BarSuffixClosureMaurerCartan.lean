module

public import JainFirst.BarSuffixClosureCoalgebra
public import JainFirst.BarSuffixEquationsUnits
import all JainFirst.BarSuffixClosurePaths
import all JainFirst.BarSuffixClosureCoalgebra
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.HochschildBarStasheff
import all TauCeti.LinearAlgebra.TensorCoalgebra.Basic
import all TauCeti.LinearAlgebra.TensorCoalgebra.Primitives

/-!
# Maurer–Cartan coefficients of the suffix matrix

Evaluation of the full prefix-word matrix is the Maurer–Cartan sum of the deletion
matrix. The checked suffix differential identity identifies this with the mixed
scalar/deletion terms contributed by strict units.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

private theorem maurerCartan_const (r : Fin l → Fin l → Q.hom A A) (i j : Fin l) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A) r i j =
      ∑ k : Fin l, ∑ mid : Fin k.val → Fin l,
        let p : Fin (k.val + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
        C.m (k.val + 1) (fun _ ↦ A) (fun e ↦ r (p e.castSucc) (p e.succ)) := by
  simp only [OneSidedTwistedComplex.maurerCartan, ParityLinearQuiver.Operations.extend_apply,
    map_sum, Function.comp_apply, Q.π_ι, OneSidedTwistedComplex.path]
  rfl

private theorem taylor_matrixPathWord (r : Fin l → Fin l → Q.hom A A) (i j : Fin l)
    {n : ℕ} (mid : Fin n → Fin l) :
    (BarPaths.taylor C (label X A Y)
      (matrixPathWord (K := K) (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (r a c))
        i j mid)) (1, 1) =
      let p : Fin (n + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
      C.m (n + 1) (fun _ ↦ A) (fun e ↦ r (p e.castSucc) (p e.succ)) := by
  let p : Fin (n + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
  change (BarPaths.taylor C (label X A Y)
    (BarPaths.word (label X A Y) (by omega) (fun _ : Fin (n + 1 + 1) ↦ 1)
      (fun e ↦ r (p e.castSucc) (p e.succ)))) (1, 1) = _
  rw [BarPaths.taylor_word]
  simp only [BarPaths.edgeIn, LinearMap.single_apply, Pi.single_eq_same]
  rfl

/-- Taylor evaluation of a prefix coefficient is the corresponding checked suffix-prefix
evaluation coefficient. -/
theorem taylor_suffixPrefixWord (i j : Fin l) :
    (BarPaths.taylor C (label X A Y) (suffixPrefixWord X A Y b i j)) (1, 1) =
      rightCoordinate b j (evaluateSuffixPrefixes X A Y C N (b i)) := by
  have h := map_rightCoordinate b j
    (LinearMap.proj (1, 1) ∘ₗ BarPaths.taylor C (label X A Y))
    (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
      (deconcatenation K _ (b i).val))
  simp only [suffixPrefixWord, coactionWord, evaluateSuffixPrefixes, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply, TensorProduct.map_map,
    LinearMap.comp_id, LinearMap.id_comp] at h ⊢
  convert h using 1

/-- The Maurer–Cartan expression of the deletion matrix is the checked prefix evaluation.
The only ordering premise is strict triangularity of deletion in the chosen basis. -/
theorem maurerCartan_suffixDeletion
    (htri : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i j : Fin l) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
        (suffixDeletion X A Y b) i j =
      rightCoordinate b j (evaluateSuffixPrefixes X A Y C N (b i)) := by
  rw [← taylor_suffixPrefixWord C X A Y b i j,
    suffixPrefixWord_eq_matrixWordSum X A Y b htri]
  simp only [matrixWordSum, matrixWordPower, map_sum, Finset.sum_apply,
    taylor_matrixPathWord]
  rw [maurerCartan_const]
  rw [← Fin.sum_univ_eq_sum_range]

private def matrixTaylorTerm (r : Fin l → Fin l → Q.hom A A) (n : ℕ) (i j : Fin l) :
    Q.hom A A :=
  ∑ mid : Fin n → Fin l,
    let p : Fin (n + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
    C.m (n + 1) (fun _ ↦ A) (fun e ↦ r (p e.castSucc) (p e.succ))

private theorem matrixTaylorTerm_zero (r : Fin l → Fin l → Q.hom A A) (i j : Fin l) :
    matrixTaylorTerm C A r 0 i j = C.m.differential A A (r i j) := by
  rw [matrixTaylorTerm, Fintype.sum_unique]
  trans C.m 1 (fun _ ↦ A) (fun _ ↦ r i j)
  · apply congrArg (C.m 1 (fun _ ↦ A))
    funext e
    fin_cases e
    simp
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  · exact JainFirst.HochschildBar.endOperations_one C.m A (r i j)

private theorem constant_two (t : Fin 2 → Q.hom A A) :
    C.m 2 (fun _ ↦ A) t = C.m.comp A A A (t 0) (t 1) := by
  apply Q.inclusion_injective A A
  have hY : (![A, A, A] : Fin 3 → O) = fun _ ↦ A := by
    funext e
    fin_cases e <;> rfl
  have h := C.m.extend_two A A A (t 0) (t 1)
  rw [hY, ParityLinearQuiver.Operations.extend_apply] at h
  rw [← h]
  congr 2
  funext e
  fin_cases e <;> simp

private theorem matrixTaylorTerm_one (r : Fin l → Fin l → Q.hom A A) (i j : Fin l) :
    matrixTaylorTerm C A r 1 i j = ∑ k, C.m.comp A A A (r i k) (r k j) := by
  classical
  unfold matrixTaylorTerm
  rw [← ((Equiv.funUnique (Fin 1) (Fin l)).symm).sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [constant_two]
  simp
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.cons_succ,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private theorem maurerCartan_three (n : ℕ)
    (r : Fin (n + 2) → Fin (n + 2) → Q.hom A A) (i j : Fin (n + 2)) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin (n + 2) ↦ A) r i j =
      C.m.differential A A (r i j) + (∑ k, C.m.comp A A A (r i k) (r k j)) +
        ∑ k : Fin n, matrixTaylorTerm C A r (k.val + 2) i j := by
  rw [maurerCartan_const]
  change (∑ k : Fin (n + 2), matrixTaylorTerm C A r k.val i j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, matrixTaylorTerm_zero, matrixTaylorTerm_one]
  abel

private theorem matrixTaylorTerm_suffixTwisting {unit : Q.hom A A}
    (h : StrictUnitEquations C A unit) {n : ℕ} (hn : 2 ≤ n) (i j : Fin l) :
    matrixTaylorTerm C A (suffixTwisting X A Y C b unit) n i j =
      matrixTaylorTerm C A (suffixDeletion X A Y b) n i j := by
  apply Finset.sum_congr rfl
  intro mid _
  let p : Fin (n + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
  apply Q.inclusion_injective A A
  have he := higher_suffixTwisting C A h X Y b (by omega : 3 ≤ n + 1) p
  simpa only [ParityLinearQuiver.Operations.extend_included] using he

/-- Strict units and the checked suffix identities imply the full Maurer–Cartan equation
whenever the scalar differential and deletion are separately strictly triangular. -/
theorem maurerCartan_suffixTwisting {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (hd : ∀ i j, j ≤ i → suffixScalar C X A Y b i j = 0)
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i j : Fin l) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
      (suffixTwisting X A Y C b unit) i j = 0 := by
  classical
  rcases l with _ | (_ | n)
  · exact i.elim0
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    have hzero : suffixTwisting X A Y C b unit (0 : Fin 1) 0 = 0 := by
      rw [suffixTwisting_eq, hd 0 0 le_rfl, hr 0 0 le_rfl, zero_smul, zero_add]
    rw [maurerCartan_const]
    rw [Fin.sum_univ_one]
    change matrixTaylorTerm C A (suffixTwisting X A Y C b unit) 0 0 0 = 0
    rw [matrixTaylorTerm_zero, hzero, map_zero]
  · rw [maurerCartan_three, differential_suffixTwisting C A h X Y b,
      sum_comp_suffixTwisting C A h X Y b]
    have hh (k : Fin n) := matrixTaylorTerm_suffixTwisting C X A Y b h
      (n := k.val + 2) (by omega) i j
    simp_rw [hh]
    have he := maurerCartan_suffixDeletion C X A Y b hr i j
    rw [maurerCartan_three] at he
    have hc := BarPaths.add_self_eq_zero (K := K)
      (rightCoordinate b j (evaluateSuffixPrefixes X A Y C N (b i)))
    rw [← he] at hc ⊢
    convert hc using 1
    abel

end JainFirst.AInfinityCategory.TwoSidedBar
