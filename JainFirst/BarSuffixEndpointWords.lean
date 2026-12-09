module

public import JainFirst.BarSuffixClosure
import all JainFirst.BarSuffixClosurePaths
import all JainFirst.BarSuffixClosureCoalgebra
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityTwoSidedBar
import all JainFirst.ParityBarPaths

/-!
# Endpoint words of finite suffix complexes

The suffix basis reconstructs the outgoing words by a triangular first-letter recurrence.
The same first-letter cut reconstructs a finite two-sided bar chain from its incoming row.
These are identities of tensor words, before applying any higher operation.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

section Words

variable {K : Type w} [Field K] {M : Type v} [AddCommGroup M] [Module K M]
  {l : ℕ}

/-- A path of matrix letters ending in a specified outgoing letter. -/
def outgoingPathWord (r : Fin l → Fin l → M) (g : Fin l → M) (i : Fin l)
    {n : ℕ} (mid : Fin n → Fin l) : ReducedTensorWords K M :=
  let p : Fin (n + 1) → Fin l := Fin.cons i mid
  of K M ⟨n + 1, by omega⟩ (PiTensorProduct.tprod K
    (Fin.snoc (fun e : Fin n ↦ r (p e.castSucc) (p e.succ)) (g (p (Fin.last n)))))

private theorem outgoingPathWord_zero (r : Fin l → Fin l → M) (g : Fin l → M)
    (i : Fin l) (mid : Fin 0 → Fin l) :
    outgoingPathWord (K := K) r g i mid = ofLetter K M (g i) := by
  rw [outgoingPathWord, ofLetter_eq_of_tprod]
  congr 2

private theorem outgoingPathWord_cons (r : Fin l → Fin l → M) (g : Fin l → M)
    (i j : Fin l) {n : ℕ} (mid : Fin n → Fin l) :
    outgoingPathWord (K := K) r g i (Fin.cons j mid) =
      prepend K M (r i j) (outgoingPathWord r g j mid) := by
  rw [outgoingPathWord, outgoingPathWord, prepend_of_tprod]
  rw [Fin.cons_snoc_eq_snoc_cons]
  congr 2
  · funext e
    induction e using Fin.cases with
    | zero => rfl
    | succ e => rfl

private def outgoingWordSum (r : Fin l → Fin l → M) (g : Fin l → M)
    (n : ℕ) (i : Fin l) : ReducedTensorWords K M :=
  ∑ k ∈ Finset.range n, ∑ mid : Fin k → Fin l, outgoingPathWord r g i mid

private theorem outgoingWordSum_succ (r : Fin l → Fin l → M) (g : Fin l → M)
    (n : ℕ) (i : Fin l) :
    outgoingWordSum (K := K) r g (n + 1) i =
      ofLetter K M (g i) + ∑ j, prepend K M (r i j) (outgoingWordSum r g n j) := by
  classical
  rw [outgoingWordSum, Finset.sum_range_succ']
  simp only [outgoingPathWord_zero, Fintype.sum_unique]
  rw [add_comm]
  congr 1
  simp only [outgoingWordSum, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin l)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, outgoingPathWord_cons]

/-- A triangular outgoing recurrence is the finite sum of all paths to the outgoing letter. -/
theorem outgoing_eq_sum_pathWords (r : Fin l → Fin l → M) (g : Fin l → M)
    (hr : ∀ i j, j ≤ i → r i j = 0) (W : Fin l → ReducedTensorWords K M)
    (hW : ∀ i, W i = ofLetter K M (g i) + ∑ j, prepend K M (r i j) (W j))
    (i : Fin l) :
    W i = ∑ k : Fin (l + 1), ∑ mid : Fin k.val → Fin l, outgoingPathWord r g i mid := by
  classical
  have key : ∀ n i, l ≤ (i : Fin l).val + n → W i = outgoingWordSum r g n i := by
    intro n
    induction n with
    | zero => intro i hi; have := i.isLt; omega
    | succ n ih =>
      intro i hi
      rw [hW i, outgoingWordSum_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ i
      · rw [hr i j hj, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      · rw [ih j (by have hji : i.val < j.val := lt_of_not_ge hj; omega)]
  rw [key (l + 1) i (by omega), outgoingWordSum]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

end Words

section Suffix

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O) {N l : ℕ}
  (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

private theorem suffix_letter (z : suffixes (Q := Q) X A Y N) :
    letter K _ z.val = BarPaths.edgeIn (label X A Y) (1, 2) (suffixOutput X A Y N z) := by
  let L := letter K (BarPaths.Edges (Q := Q) (label X A Y))
  let R := BarPaths.edgeIn (label X A Y) (1, 2) ∘ₗ readArrow (Q := Q) X A Y (1, 2)
  have h : suffixes (Q := Q) X A Y N ≤ LinearMap.ker (L - R) := by
    apply iSup_le
    rintro ⟨n, hn⟩ _ ⟨a, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      congr 1
      change L (embedSuffix X A Y n (PiTensorProduct.tprod K x)) = _
      change letter K _ (embedSuffix X A Y n (PiTensorProduct.tprod K x)) =
        BarPaths.edgeIn (label X A Y) (1, 2)
          (letter K _ (embedSuffix X A Y n (PiTensorProduct.tprod K x)) (1, 2))
      rw [embedSuffix_tprod]
      cases n with
      | zero =>
        simp [BarPaths.word_one, BarPaths.edgeIn, suffixPath]
      | succ n =>
        simp only [BarPaths.word,
          of_tprod_eq_subword K (show 0 < n + 1 + 1 by omega),
          letter_subword_of_ne_one K _ _ _ (show n + 1 + 1 ≠ 1 by omega),
          Pi.zero_apply, map_zero]

    | add a c ha hc => simp only [map_add, ha, hc]
  exact sub_eq_zero.mp (h z.property)

/-- Each suffix basis vector is its last-arrow term plus its deletion recurrence. -/
theorem suffix_word_recurrence (i : Fin l) :
    (b i).val = ofLetter K _
        (BarPaths.edgeIn (label X A Y) (1, 2) (suffixOutput X A Y N (b i))) +
      ∑ j, prepend K _
        (BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b i j)) (b j).val := by
  have h := word_eq_letter_add_prepend_cut (b i).val
  rw [suffix_letter X A Y] at h
  have hcut : TensorProduct.map (letter K _) LinearMap.id
      (deconcatenation K _ (b i).val) =
      TensorProduct.map (BarPaths.edgeIn (label X A Y) (1, 1))
        (suffixes X A Y N).subtype (stripSuffix X A Y N (b i)) := by
    calc
      _ = TensorProduct.map (letter K _) (suffixes X A Y N).subtype
          (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
            (deconcatenation K _ (b i).val)) := by
        have hfix := congrArg (TensorProduct.map (letter K _) LinearMap.id)
          (suffixCoaction_fix X A Y N (b i))
        simpa only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] using
          hfix.symm
      _ = TensorProduct.map LinearMap.id (suffixes X A Y N).subtype
          (TensorProduct.map (letter K _) (projectSuffixes X A Y N)
            (deconcatenation K _ (b i).val)) := by
        simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
      _ = _ := by
        rw [suffixFirstCoaction X A Y N (b i)]
        simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  rw [hcut, stripSuffix_basis X A Y b i] at h
  simpa only [map_sum, TensorProduct.map_tmul, Submodule.subtype_apply,
    TensorProduct.lift.tmul] using h

/-- The suffix word is the bounded sum of deletion paths followed by the outgoing arrow. -/
theorem suffix_word_eq_sum_outgoingPathWord
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i : Fin l) :
    (b i).val = ∑ k : Fin (l + 1), ∑ mid : Fin k.val → Fin l,
      outgoingPathWord
        (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b a c))
        (fun a ↦ BarPaths.edgeIn (label X A Y) (1, 2) (suffixOutput X A Y N (b a))) i mid :=
  outgoing_eq_sum_pathWords _ _ (fun i j hij ↦ by rw [hr i j hij, map_zero])
    (fun i ↦ (b i).val) (suffix_word_recurrence X A Y b) i

end Suffix

end JainFirst.AInfinityCategory.TwoSidedBar
