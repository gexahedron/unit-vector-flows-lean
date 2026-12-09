module

public import JainFirst.BarSuffixEndpointWords
import all JainFirst.BarSuffixClosureCoalgebra
import all JainFirst.ParityTwoSidedBar
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths

/-!
# Incoming prefix words of a finite bar truncation

Taking coordinates of every cut of a two-sided word gives an incoming row of reduced
words. Coassociativity and the suffix projection identify its coproduct with multiplication
by the suffix prefix matrix.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

private theorem eq_on_truncation {V : Type*} [AddCommGroup V] [Module K V]
    (F G : Chains (Q := Q) X A Y →ₗ[K] V) {N : ℕ}
    (h : ∀ n, n ≤ N → ∀ x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2)),
      F (pure X A Y x) = G (pure X A Y x))
    (z : Chains (Q := Q) X A Y) (hz : z ∈ lengthFiltration X A Y N) : F z = G z := by
  classical
  have hl (n : ℕ) (hn : n ≤ N) (a : Length (Q := Q) X A Y n) :
      F (DirectSum.lof K ℕ _ n a) = G (DirectSum.lof K ℕ _ n a) := by
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c x => simpa only [map_smul, pure] using congrArg (c • ·) (h n hn x)
    | add a c ha hc => simp only [map_add, ha, hc]
  have hs := DirectSum.sum_support_of z
  rw [← hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  exact hl n (le_of_not_gt fun h ↦ (DFinsupp.mem_support_iff.mp hn) (hz n h)) _

/-- Every right half of a finite two-sided bar cut lies in the finite suffix module. -/
theorem barCoaction_fix {N : ℕ} (z : Chains (Q := Q) X A Y)
    (hz : z ∈ lengthFiltration X A Y N) :
    TensorProduct.map LinearMap.id (suffixes X A Y N).subtype
        (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
          (deconcatenation K _ (embed X A Y z))) =
      deconcatenation K _ (embed X A Y z) := by
  let := Module.addCommMonoidToAddCommGroup K
    (M := ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)))
  apply eq_on_truncation X A Y
    (TensorProduct.map LinearMap.id (suffixes X A Y N).subtype ∘ₗ
      TensorProduct.map LinearMap.id (projectSuffixes X A Y N) ∘ₗ
        deconcatenation K _ ∘ₗ embed X A Y)
    (deconcatenation K _ ∘ₗ embed X A Y) ?_ z hz
  intro n hn x
  simp only [LinearMap.comp_apply, embed_pure, BarPaths.word,
    of_tprod_eq_subword K (show 0 < n + 2 by omega), deconcatenation_subword, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' := Finset.mem_Ioo.mp hc
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, Nat.zero_add,
    Submodule.subtype_apply]
  have htail := right_subword_mem_suffixes (Q := Q) X A Y hc' (by omega : n + 2 ≤ N + 2)
    (path (n + 2)) (fun j hj ↦ by
      unfold path suffixPath
      rw [ite_eq_right (by omega : j.val ≠ 0)]) x
  exact congrArg (fun y ↦ subword K (BarPaths.letters (label X A Y) (path (n + 2)) x)
    0 c ⊗ₜ[K] y)
    (congrArg Subtype.val (projectSuffixes_coe X A Y N ⟨_, htail⟩))

private theorem barFirstCoaction (N : ℕ) (z : Chains (Q := Q) X A Y) :
    TensorProduct.map (letter K _) (projectSuffixes X A Y N)
        (deconcatenation K _ (embed X A Y z)) =
      TensorProduct.map (BarPaths.edgeIn (label X A Y) (0, 1)) LinearMap.id
        (firstCut X A Y N z) := by
  let L := TensorProduct.map (letter K _) (projectSuffixes (Q := Q) X A Y N) ∘ₗ
    deconcatenation K _ ∘ₗ embed X A Y
  let R := TensorProduct.map (BarPaths.edgeIn (label X A Y) (0, 1)) LinearMap.id ∘ₗ
    firstCut (Q := Q) X A Y N
  have he : L = R := by
    apply hom_ext X A Y
    intro n x
    change TensorProduct.map (letter K _) (projectSuffixes X A Y N)
      (deconcatenation K _ (embed X A Y (pure X A Y x))) =
        TensorProduct.map (BarPaths.edgeIn (label X A Y) (0, 1)) LinearMap.id
          (firstCut X A Y N (pure X A Y x))
    rw [embed_pure, firstCut_pure]
    simp only [TensorProduct.map_tmul,
      LinearMap.id_apply, BarPaths.word,
      of_tprod_eq_subword K (show 0 < n + 2 by omega), deconcatenation_subword, map_sum]
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)]
    · simp [readArrow, subword_one K _ _ (show 0 < n + 2 by omega),
        BarPaths.letters, BarPaths.edgeIn, BarPaths.edge, path]
    · intro c _ hc
      simp only [letter_subword_of_ne_one K _ _ _ hc,
        TensorProduct.zero_tmul]
  exact LinearMap.congr_fun he z

private theorem bar_letter_zero (z : Chains (Q := Q) X A Y) :
    letter K _ (embed X A Y z) = 0 := by
  have h : letter K _ ∘ₗ embed (Q := Q) X A Y = 0 := by
    apply hom_ext X A Y
    intro n x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, embed_pure, BarPaths.word,
      of_tprod_eq_subword K (show 0 < n + 2 by omega),
      letter_subword_of_ne_one K _ _ _ (show n + 2 ≠ 1 by omega)]
  exact LinearMap.congr_fun h z

variable {N l : ℕ}
  (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

/-- Prefix words of a bar chain, in coordinates of its suffix factor. -/
def incomingPrefixWord (z : Chains (Q := Q) X A Y) (j : Fin l) :
    ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) :=
  rightCoordinate b j (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
    (deconcatenation K _ (embed X A Y z)))

/-- A finite two-sided bar word is reconstructed from its incoming row and suffix basis. -/
theorem bar_word_eq_sum_incoming (z : Chains (Q := Q) X A Y)
    (hz : z ∈ lengthFiltration X A Y N) :
    embed X A Y z = ∑ i, prepend K _
      (BarPaths.edgeIn (label X A Y) (0, 1) (suffixInput X A Y b z i)) (b i).val := by
  have h := word_eq_letter_add_prepend_cut (embed X A Y z)
  rw [bar_letter_zero X A Y z, map_zero, zero_add] at h
  have hcut : TensorProduct.map (letter K _) LinearMap.id
      (deconcatenation K _ (embed X A Y z)) =
      TensorProduct.map (BarPaths.edgeIn (label X A Y) (0, 1))
        (suffixes X A Y N).subtype (firstCut X A Y N z) := by
    calc
      _ = TensorProduct.map (letter K _) (suffixes X A Y N).subtype
          (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
            (deconcatenation K _ (embed X A Y z))) := by
        have hfix := congrArg (TensorProduct.map (letter K _) LinearMap.id)
          (barCoaction_fix X A Y z hz)
        simpa only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] using
          hfix.symm
      _ = TensorProduct.map LinearMap.id (suffixes X A Y N).subtype
          (TensorProduct.map (letter K _) (projectSuffixes X A Y N)
            (deconcatenation K _ (embed X A Y z))) := by
        simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
      _ = _ := by
        rw [barFirstCoaction X A Y N z]
        simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  rw [hcut, firstCut_basis X A Y b z] at h
  simpa only [map_sum, TensorProduct.map_tmul, Submodule.subtype_apply,
    TensorProduct.lift.tmul] using h

/-- The first-letter coefficient of an incoming prefix is the incoming-row coefficient. -/
theorem incomingPrefixWord_letter (z : Chains (Q := Q) X A Y) (j : Fin l) :
    letter K _ (incomingPrefixWord X A Y b z j) =
      BarPaths.edgeIn (label X A Y) (0, 1) (suffixInput X A Y b z j) := by
  have h := congrArg (rightCoordinate b j) (barFirstCoaction X A Y N z)
  have hleft := map_rightCoordinate b j (letter K _)
    (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
      (deconcatenation K _ (embed X A Y z)))
  simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at hleft
  rw [← hleft, ← map_rightCoordinate] at h
  exact h

/-- Incoming prefixes satisfy the right-comodule equation over the suffix prefix matrix. -/
theorem incomingPrefixWord_coproduct (z : Chains (Q := Q) X A Y)
    (hz : z ∈ lengthFiltration X A Y N) (j : Fin l) :
    deconcatenation K _ (incomingPrefixWord X A Y b z j) =
      ∑ i, incomingPrefixWord X A Y b z i ⊗ₜ[K] suffixPrefixWord X A Y b i j := by
  classical
  have hslice (w : TaggedWords (Q := Q) X A Y) :
      rightCoordinate b j (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
        (deconcatenation K _ w)) =
      wordRightSlice (b.coord j ∘ₗ projectSuffixes X A Y N) (deconcatenation K _ w) := by
    have he (t : TaggedWords (Q := Q) X A Y ⊗[K] TaggedWords (Q := Q) X A Y) :
        rightCoordinate b j (TensorProduct.map LinearMap.id (projectSuffixes X A Y N) t) =
        wordRightSlice (b.coord j ∘ₗ projectSuffixes X A Y N) t := by
      induction t using TensorProduct.inductionOn with
      | tmul a c => simp [wordRightSlice_tmul]
      | add a c ha hc => simp only [map_add, ha, hc]
    exact he _
  have hbasis : ∑ i, incomingPrefixWord X A Y b z i ⊗ₜ[K] (b i).val =
      deconcatenation K _ (embed X A Y z) := by
    have he := congrArg (TensorProduct.map LinearMap.id (suffixes X A Y N).subtype)
      (sum_rightCoordinate b (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
        (deconcatenation K _ (embed X A Y z))))
    simpa only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      incomingPrefixWord, Submodule.subtype_apply, barCoaction_fix X A Y z hz] using he
  rw [incomingPrefixWord, hslice, deconcatenation_wordRightSlice, ← hbasis]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    ← hslice]
  rfl

/-- The incoming prefix row is its initial arrow plus the suffix deletion path expansion. -/
theorem incomingPrefixWord_eq_paths
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0)
    (z : Chains (Q := Q) X A Y) (hz : z ∈ lengthFiltration X A Y N) (j : Fin l) :
    incomingPrefixWord X A Y b z j =
      ofLetter K _ (BarPaths.edgeIn (label X A Y) (0, 1) (suffixInput X A Y b z j)) +
        ∑ i, prepend K _ (BarPaths.edgeIn (label X A Y) (0, 1) (suffixInput X A Y b z i))
          (matrixWordSum
            (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b a c))
            l i j) := by
  conv_lhs => rw [word_eq_letter_add_prepend_cut (incomingPrefixWord X A Y b z j)]
  rw [incomingPrefixWord_coproduct X A Y b z hz j]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    incomingPrefixWord_letter, TensorProduct.lift.tmul,
    suffixPrefixWord_eq_matrixWordSum X A Y b hr]

variable [CharP K 2] (C : AInfinityCategory Q)

/-- Taylor evaluation of an incoming prefix is its coefficient in the bar-prefix action. -/
theorem taylor_incomingPrefixWord (z : Chains (Q := Q) X A Y) (j : Fin l) :
    (BarPaths.taylor C (label X A Y) (incomingPrefixWord X A Y b z j)) (0, 1) =
      rightCoordinate b j (evaluateBarPrefixes X A Y C N z) := by
  have h := map_rightCoordinate b j
    (LinearMap.proj (0, 1) ∘ₗ BarPaths.taylor C (label X A Y))
    (TensorProduct.map LinearMap.id (projectSuffixes X A Y N)
      (deconcatenation K _ (embed X A Y z)))
  simp only [incomingPrefixWord, evaluateBarPrefixes, LinearMap.comp_apply,
    LinearMap.proj_apply, TensorProduct.map_map, LinearMap.comp_id,
    LinearMap.id_comp] at h ⊢
  exact h

/-- Evaluation of a finite bar chain is the sum of its incoming, deletion and outgoing paths. -/
theorem evaluate_eq_sum_endpoint_paths
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0)
    (z : Chains (Q := Q) X A Y) (hz : z ∈ lengthFiltration X A Y N) :
    evaluate C X A Y z =
      ∑ i, ∑ n : Fin (l + 1), ∑ mid : Fin n.val → Fin l,
        (BarPaths.taylor C (label X A Y)
          (prepend K _
            (BarPaths.edgeIn (label X A Y) (0, 1) (suffixInput X A Y b z i))
            (outgoingPathWord
              (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (suffixDeletion X A Y b a c))
              (fun a ↦ BarPaths.edgeIn (label X A Y) (1, 2)
                (suffixOutput X A Y N (b a))) i mid))) (0, 2) := by
  change (BarPaths.taylor C (label X A Y) (embed X A Y z)) (0, 2) = _
  rw [bar_word_eq_sum_incoming X A Y b z hz]
  simp_rw [suffix_word_eq_sum_outgoingPathWord X A Y b hr]
  simp only [map_sum, Finset.sum_apply]

end JainFirst.AInfinityCategory.TwoSidedBar
