module

public import JainFirst.BarSuffixEquationsCoordinates
public import TauCeti.LinearAlgebra.TensorCoalgebra.Primitives
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coassoc
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.ParityBarSuffix

/-!
# Finite word expansions of triangular recurrences

A strictly triangular first-letter recurrence has a unique solution. Its solution is the
sum of the words along all paths of bounded length. Applying a linear Taylor map to this
identity gives the corresponding finite sum of higher operations.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe w v

variable {K : Type w} [Field K] {M : Type v} [AddCommGroup M] [Module K M]
  {l : ℕ}

/-- The word along a path with specified endpoints and intermediate vertices. -/
def matrixPathWord (r : Fin l → Fin l → M) (i j : Fin l) {n : ℕ}
    (mid : Fin n → Fin l) : ReducedTensorWords K M :=
  let p : Fin (n + 1 + 1) → Fin l := Fin.cons i (Fin.snoc mid j)
  ReducedTensorWords.of K M ⟨n + 1, by omega⟩
    (PiTensorProduct.tprod K (fun e ↦ r (p e.castSucc) (p e.succ)))

/-- Sum the words along paths with exactly `n + 1` edges. -/
def matrixWordPower (r : Fin l → Fin l → M) (n : ℕ) (i j : Fin l) :
    ReducedTensorWords K M :=
  ∑ mid : Fin n → Fin l, matrixPathWord r i j mid

private theorem matrixPathWord_nil (r : Fin l → Fin l → M) (i j : Fin l)
    (mid : Fin 0 → Fin l) : matrixPathWord r i j mid = ofLetter K M (r i j) := by
  rw [matrixPathWord, ofLetter_eq_of_tprod]
  congr 2
  funext e
  rw [Fin.fin_one_eq_zero e]
  rfl

/-- The length-one matrix word is its matrix entry. -/
@[simp]
theorem matrixWordPower_zero (r : Fin l → Fin l → M) (i j : Fin l) :
    matrixWordPower (K := K) r 0 i j = ofLetter K M (r i j) := by
  simp only [matrixWordPower, matrixPathWord_nil, Fintype.sum_unique]

private theorem matrixPathWord_cons (r : Fin l → Fin l → M) (i j k : Fin l)
    {n : ℕ} (mid : Fin n → Fin l) :
    matrixPathWord (K := K) r i j (Fin.cons k mid) =
      prepend K M (r i k) (matrixPathWord r k j mid) := by
  rw [matrixPathWord, matrixPathWord, prepend_of_tprod]
  simp only [← Fin.cons_snoc_eq_snoc_cons]
  congr 2
  funext e
  induction e using Fin.cases with
  | zero => rfl
  | succ e => rfl

/-- Increasing the path length prepends the first edge and sums over its target. -/
theorem matrixWordPower_succ (r : Fin l → Fin l → M) (n : ℕ) (i j : Fin l) :
    matrixWordPower (K := K) r (n + 1) i j =
      ∑ k, prepend K M (r i k) (matrixWordPower r n k j) := by
  classical
  unfold matrixWordPower
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin l)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, matrixPathWord_cons, map_sum]

/-- The finite positive-length word sum of a matrix. -/
def matrixWordSum (r : Fin l → Fin l → M) (n : ℕ) (i j : Fin l) :
    ReducedTensorWords K M :=
  ∑ k ∈ Finset.range n, matrixWordPower (K := K) r k i j

/-- The bounded word sum satisfies the first-letter recurrence. -/
theorem matrixWordSum_succ (r : Fin l → Fin l → M) (n : ℕ) (i j : Fin l) :
    matrixWordSum (K := K) r (n + 1) i j =
      ofLetter K M (r i j) + ∑ k, prepend K M (r i k) (matrixWordSum r n k j) := by
  classical
  rw [matrixWordSum, Finset.sum_range_succ']
  rw [matrixWordPower_zero]
  simp only [matrixWordPower_succ, matrixWordSum, map_sum]
  rw [Finset.sum_comm, add_comm]

/-- A triangular first-letter recurrence is its finite matrix word sum. -/
theorem eq_matrixWordSum_of_triangular_recurrence (r : Fin l → Fin l → M)
    (hr : ∀ i j, j ≤ i → r i j = 0)
    (W : Fin l → Fin l → ReducedTensorWords K M)
    (hW : ∀ i j, W i j = ofLetter K M (r i j) + ∑ k, prepend K M (r i k) (W k j))
    (i j : Fin l) : W i j = matrixWordSum (K := K) r l i j := by
  classical
  suffices key : ∀ n i j, l ≤ (i : Fin l).val + n → W i j = matrixWordSum r n i j by
    exact key l i j (by omega)
  intro n
  induction n with
  | zero => intro i j hi; have := i.isLt; omega
  | succ n ih =>
    intro i j hi
    rw [hW i j, matrixWordSum_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ≤ i
    · rw [hr i k hk, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [ih k j (by have hki : i.val < k.val := lt_of_not_ge hk; omega)]

/-- Linear evaluation of a triangular word recurrence is the bounded path sum. -/
theorem map_eq_sum_matrixPathWord {E : Type*} [AddCommGroup E] [Module K E]
    (r : Fin l → Fin l → M) (hr : ∀ i j, j ≤ i → r i j = 0)
    (W : Fin l → Fin l → ReducedTensorWords K M)
    (hW : ∀ i j, W i j = ofLetter K M (r i j) + ∑ k, prepend K M (r i k) (W k j))
    (F : ReducedTensorWords K M →ₗ[K] E) (i j : Fin l) :
    F (W i j) = ∑ k : Fin l, ∑ mid : Fin k.val → Fin l, F (matrixPathWord r i j mid) := by
  rw [eq_matrixWordSum_of_triangular_recurrence r hr W hW i j]
  simp only [matrixWordSum, matrixWordPower, map_sum]
  exact Fin.sum_univ_eq_sum_range _ _ |>.symm

/-- A reduced word is recovered from its letter and its first-letter cut. -/
theorem word_eq_letter_add_prepend_cut (w : ReducedTensorWords K M) :
    w = ofLetter K M (letter K M w) +
      TensorProduct.lift (prepend K M)
        (TensorProduct.map (letter K M) LinearMap.id (deconcatenation K M w)) := by
  have h : (LinearMap.id : Module.End K (ReducedTensorWords K M)) =
      ofLetter K M ∘ₗ letter K M + TensorProduct.lift (prepend K M) ∘ₗ
        TensorProduct.map (letter K M) LinearMap.id ∘ₗ deconcatenation K M := by
    apply linearMap_ext_ofLetter_prepend
    · intro a
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
        letter_ofLetter, deconcatenation_ofLetter, map_zero, add_zero]
    · intro a z
      have hz (t : ReducedTensorWords K M ⊗[K] ReducedTensorWords K M) :
          TensorProduct.map (letter K M) LinearMap.id
            ((prepend K M a).rTensor (ReducedTensorWords K M) t) = 0 := by
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, letter_prepend,
            TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, hx, hy, add_zero]
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
        letter_prepend, map_zero, deconcatenation_prepend, map_add,
        TensorProduct.map_tmul, letter_ofLetter, LinearMap.id_apply,
        TensorProduct.lift.tmul, hz, add_zero, zero_add]
  exact LinearMap.congr_fun h w

/-- A matrix of reduced words satisfying the coalgebra equation satisfies a first-letter
recurrence, with its letter matrix as coefficient matrix. -/
theorem comatrix_word_recurrence (W : Fin l → Fin l → ReducedTensorWords K M)
    (hW : ∀ i j, deconcatenation K M (W i j) = ∑ k, W i k ⊗ₜ[K] W k j) (i j : Fin l) :
    W i j = ofLetter K M (letter K M (W i j)) +
      ∑ k, prepend K M (letter K M (W i k)) (W k j) := by
  conv_lhs => rw [word_eq_letter_add_prepend_cut (W i j)]
  rw [hW i j]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul]

/-- A triangular matrix of letters determines a matrix of reduced words satisfying the
coalgebra equation. Its entries are the finite sums of path words. -/
theorem comatrix_word_eq_matrixWordSum (W : Fin l → Fin l → ReducedTensorWords K M)
    (hW : ∀ i j, deconcatenation K M (W i j) = ∑ k, W i k ⊗ₜ[K] W k j)
    (htri : ∀ i j, j ≤ i → letter K M (W i j) = 0) (i j : Fin l) :
    W i j = matrixWordSum (K := K) (fun a b ↦ letter K M (W a b)) l i j :=
  eq_matrixWordSum_of_triangular_recurrence _ htri W (comatrix_word_recurrence W hW) i j

end JainFirst.AInfinityCategory.TwoSidedBar
