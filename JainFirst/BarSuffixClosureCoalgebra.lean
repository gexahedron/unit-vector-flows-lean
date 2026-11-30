module

public import JainFirst.BarSuffixClosurePaths
public import JainFirst.BarSuffixEquationsOrdered
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityTwoSidedBar
import all JainFirst.ParityBarPaths
import all JainFirst.BarSuffixEquationsCoordinates

/-!
# Prefix words in a finite suffix basis

Deconcatenation restricts on its right factor to the finite suffix module. Its matrix
coefficients satisfy the coalgebra matrix equation, so the first-letter coefficients
determine all prefix words by the finite triangular path expansion.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

section Coalgebra

variable {K : Type w} [Field K] {M : Type v} [AddCommGroup M] [Module K M]

/-- Applying a linear map in the left factor commutes with taking a right coordinate. -/
theorem map_rightCoordinate {V E F : Type*} [AddCommMonoid V] [Module K V]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) (j : ι) (f : E →ₗ[K] F)
    (z : E ⊗[K] V) :
    f (rightCoordinate b j z) = rightCoordinate b j (TensorProduct.map f LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, rightCoordinate_tmul, map_smul, LinearMap.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private def wordRightSlice (f : ReducedTensorWords K M →ₗ[K] K) :
    ReducedTensorWords K M ⊗[K] ReducedTensorWords K M →ₗ[K] ReducedTensorWords K M :=
  (TensorProduct.rid K _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f

private theorem wordRightSlice_tmul (f : ReducedTensorWords K M →ₗ[K] K)
    (x y : ReducedTensorWords K M) :
    wordRightSlice f (x ⊗ₜ[K] y) = f y • x := by
  simp [wordRightSlice]

private theorem deconcatenation_wordRightSlice (f : ReducedTensorWords K M →ₗ[K] K)
    (w : ReducedTensorWords K M) :
    deconcatenation K M (wordRightSlice f (deconcatenation K M w)) =
      TensorProduct.map LinearMap.id (wordRightSlice f ∘ₗ deconcatenation K M)
        (deconcatenation K M w) := by
  have hleft (z : ReducedTensorWords K M ⊗[K] ReducedTensorWords K M) :
      TensorProduct.map LinearMap.id (wordRightSlice f)
        (TensorProduct.assoc K _ _ _
          ((deconcatenation K M).rTensor (ReducedTensorWords K M) z)) =
        deconcatenation K M (wordRightSlice f z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, wordRightSlice_tmul, map_smul]
      generalize deconcatenation K M x = t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          wordRightSlice_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      | add a b ha hb =>
        simp only [TensorProduct.add_tmul, map_add, smul_add, ha, hb]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (TensorProduct.map LinearMap.id (wordRightSlice f))
    (LinearMap.congr_fun (deconcatenation_coassoc K M) w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [hleft, LinearMap.map_lTensor] at h
  exact h

variable {l : ℕ} (S : Submodule K (ReducedTensorWords K M))
  (q : ReducedTensorWords K M →ₗ[K] S) (b : Module.Basis (Fin l) K S)

/-- Prefix words read in a finite basis of the right factor. -/
def coactionWord (i j : Fin l) : ReducedTensorWords K M :=
  rightCoordinate b j (TensorProduct.map LinearMap.id q (deconcatenation K M (b i).val))

private theorem coactionWord_eq_slice (i j : Fin l) :
    coactionWord S q b i j =
      wordRightSlice (b.coord j ∘ₗ q) (deconcatenation K M (b i).val) := by
  have h (z : ReducedTensorWords K M ⊗[K] ReducedTensorWords K M) :
      rightCoordinate b j (TensorProduct.map LinearMap.id q z) =
        wordRightSlice (b.coord j ∘ₗ q) z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, rightCoordinate_tmul, LinearMap.id_apply,
        wordRightSlice_tmul, LinearMap.comp_apply, Module.Basis.coord_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact h _

/-- Right-factor invariance turns deconcatenation into a coalgebra matrix equation. -/
theorem coactionWord_coproduct
    (hS : ∀ w : S, TensorProduct.map LinearMap.id S.subtype
      (TensorProduct.map LinearMap.id q (deconcatenation K M w.val)) =
        deconcatenation K M w.val) (i j : Fin l) :
    deconcatenation K M (coactionWord S q b i j) =
      ∑ k, coactionWord S q b i k ⊗ₜ[K] coactionWord S q b k j := by
  classical
  have hbasis : (∑ k, coactionWord S q b i k ⊗ₜ[K] (b k).val) =
      deconcatenation K M (b i).val := by
    have h := congrArg (TensorProduct.map LinearMap.id S.subtype)
      (sum_rightCoordinate b
        (TensorProduct.map LinearMap.id q (deconcatenation K M (b i).val)))
    simpa only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, hS,
      coactionWord, Submodule.subtype_apply] using h
  calc
    _ = TensorProduct.map LinearMap.id (wordRightSlice (b.coord j ∘ₗ q) ∘ₗ
          deconcatenation K M) (deconcatenation K M (b i).val) := by
      rw [coactionWord_eq_slice, deconcatenation_wordRightSlice]
    _ = _ := by
      rw [← hbasis]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        ← coactionWord_eq_slice]

/-- Triangular first-letter coefficients give all right-coaction coefficients as path words. -/
theorem coactionWord_eq_matrixWordSum
    (hS : ∀ w : S, TensorProduct.map LinearMap.id S.subtype
      (TensorProduct.map LinearMap.id q (deconcatenation K M w.val)) =
        deconcatenation K M w.val)
    (htri : ∀ i j, j ≤ i → letter K M (coactionWord S q b i j) = 0) (i j : Fin l) :
    coactionWord S q b i j = matrixWordSum (K := K)
      (fun a c ↦ letter K M (coactionWord S q b a c)) l i j :=
  comatrix_word_eq_matrixWordSum _ (coactionWord_coproduct S q b hS) htri i j

end Coalgebra

section Suffix

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

/-- Every right half of a suffix cut lies in the same finite suffix module. -/
theorem suffixCoaction_fix (N : ℕ) (w : suffixes (Q := Q) X A Y N) :
    TensorProduct.map LinearMap.id (suffixes X A Y N).subtype
        (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
          (deconcatenation K _ w.val)) = deconcatenation K _ w.val := by
  let := Module.addCommMonoidToAddCommGroup K
    (M := ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)))
  let L := TensorProduct.map LinearMap.id (suffixes (Q := Q) X A Y N).subtype ∘ₗ
    TensorProduct.map LinearMap.id (projectSuffixes X A Y N) ∘ₗ deconcatenation K _
  let R := deconcatenation K (BarPaths.Edges (Q := Q) (label X A Y))
  have h : suffixes (Q := Q) X A Y N ≤ LinearMap.ker (L - R) := by
    apply iSup_le
    intro n
    rintro _ ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul]
      congr 1
      change L (embedSuffix X A Y n.val (PiTensorProduct.tprod K x)) = _
      simp only [L, R, LinearMap.comp_apply, embedSuffix_tprod, BarPaths.word,
        of_tprod_eq_subword K (show 0 < n.val + 1 by omega), deconcatenation_subword,
        map_sum]
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := Finset.mem_Ioo.mp hc
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Nat.zero_add,
        Submodule.subtype_apply]
      have htail := right_subword_mem_suffixes (Q := Q) X A Y hc'
        (show n.val + 1 ≤ N + 2 by have := n.isLt; omega)
        (suffixPath (n.val + 1)) (fun _ _ ↦ rfl) x
      exact congrArg (fun y ↦ subword K
        (BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x) 0 c ⊗ₜ[K] y)
        (congrArg Subtype.val (projectSuffixes_coe X A Y N ⟨_, htail⟩))
    | add x y hx hy => simp only [map_add, hx, hy]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h w.property))

private theorem suffixFirstCoaction (N : ℕ) (w : suffixes (Q := Q) X A Y N) :
    TensorProduct.map (letter K _) (projectSuffixes X A Y N) (deconcatenation K _ w.val) =
      TensorProduct.map (BarPaths.edgeIn (label X A Y) (1, 1)) LinearMap.id
        (stripSuffix X A Y N w) := by
  let L := TensorProduct.map (letter K _) (projectSuffixes (Q := Q) X A Y N) ∘ₗ
    deconcatenation K _
  let R := TensorProduct.map (BarPaths.edgeIn (label X A Y) (1, 1)) LinearMap.id ∘ₗ
    firstCutAt (Q := Q) X A Y N (1, 1)
  have h : suffixes (Q := Q) X A Y N ≤ LinearMap.ker (L - R) := by
    apply iSup_le
    intro n
    rintro _ ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul]
      congr 1
      change L (embedSuffix X A Y n.val (PiTensorProduct.tprod K x)) = _
      simp only [L, R, firstCutAt, LinearMap.comp_apply, embedSuffix_tprod, BarPaths.word,
        of_tprod_eq_subword K (show 0 < n.val + 1 by omega), deconcatenation_subword,
        map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := Finset.mem_Ioo.mp hc
      by_cases hc1 : c = 1
      · subst c
        rw [subword_one K _ _ (by omega), letter_ofLetter]
        have hfirst : BarPaths.edge (suffixPath (n.val + 1)) (0 : Fin (n.val + 1)) =
            (1, 1) := by
          have hn : n.val ≠ 0 := by omega
          simp [BarPaths.edge, suffixPath, hn]
        have hletter :
            BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x 0 =
              BarPaths.edgeIn (label X A Y) (1, 1)
                (BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x 0 (1, 1)) := by
          have hedge (e : Fin 3 × Fin 3) (he : e = (1, 1))
              (a : BarPaths.EdgeHom (Q := Q) (label X A Y) e) :
              BarPaths.edgeIn (label X A Y) e a =
                BarPaths.edgeIn (label X A Y) (1, 1)
                  (BarPaths.edgeIn (label X A Y) e a (1, 1)) := by
            subst e
            simp [BarPaths.edgeIn]
          exact hedge _ hfirst (x 0)
        simp only [readArrow, LinearMap.comp_apply, LinearMap.proj_apply, letter_ofLetter]
        convert congrArg (fun y ↦ y ⊗ₜ[K] projectSuffixes X A Y N
          (subword K (BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x)
            (0 + 1) (n.val + 1 - 1))) hletter using 1
        all_goals congr 2
      · rw [letter_subword_of_ne_one K _ _ _ hc1]
        simp only [readArrow, LinearMap.comp_apply,
          letter_subword_of_ne_one K _ _ _ hc1, map_zero, TensorProduct.zero_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h w.property))

variable {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

/-- The full prefix-word matrix of finite suffixes. -/
def suffixPrefixWord (i j : Fin l) :
    ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) :=
  coactionWord (suffixes X A Y N) (projectSuffixes X A Y N) b i j

/-- Deconcatenation of prefix coefficients is matrix multiplication in tensor words. -/
theorem suffixPrefixWord_coproduct (i j : Fin l) :
    deconcatenation K _ (suffixPrefixWord X A Y b i j) =
      ∑ k, suffixPrefixWord X A Y b i k ⊗ₜ[K] suffixPrefixWord X A Y b k j :=
  coactionWord_coproduct _ _ b (suffixCoaction_fix X A Y N) i j

/-- The first-letter part of the prefix matrix is the tagged deletion matrix. -/
theorem suffixPrefixWord_letter (i j : Fin l) :
    letter K _ (suffixPrefixWord X A Y b i j) =
      BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b i j) := by
  have h := congrArg (rightCoordinate b j) (suffixFirstCoaction X A Y N (b i))
  have hleft := map_rightCoordinate b j (letter K _)
    (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
      (deconcatenation K _ (b i).val))
  simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at hleft
  rw [← hleft, ← map_rightCoordinate] at h
  exact h

/-- In any basis with triangular deletion, every prefix coefficient is the finite sum of
the corresponding deletion path words. -/
theorem suffixPrefixWord_eq_matrixWordSum
    (htri : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i j : Fin l) :
    suffixPrefixWord X A Y b i j = matrixWordSum (K := K)
      (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b a c)) l i j := by
  have h := comatrix_word_eq_matrixWordSum (suffixPrefixWord X A Y b)
    (suffixPrefixWord_coproduct X A Y b) (fun i j hij ↦ by
      rw [suffixPrefixWord_letter, htri i j hij, map_zero]) i j
  simpa only [suffixPrefixWord_letter] using h

end Suffix

end JainFirst.AInfinityCategory.TwoSidedBar
