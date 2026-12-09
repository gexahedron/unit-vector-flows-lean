module

public import JainFirst.BarSuffixEquationsDeletion
public import JainFirst.BarSuffixEquationsUnits
public import JainFirst.TwistedUnits
import all JainFirst.BarSuffixEquationsGrading
import all JainFirst.BarSuffixEquationsUnits
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths
import all JainFirst.ParityTwoSidedBar

/-!
# Strict units and parity of the finite incoming row

The global strict units imply the mixed unit equations used by the suffix construction.
On a finite bar truncation, the first-arrow cut preserves total parity. The finite length
restriction is essential because the chosen projection onto suffixes uses an arbitrary
vector-space complement.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

/-- Global strict units satisfy all mixed suffix unit equations at each object. -/
theorem strictUnitEquations_of_strictUnits (U : C.StrictUnits) (A : O) :
    StrictUnitEquations C A (U.unit A) := by
  unfold StrictUnitEquations
  refine ⟨U.even A, U.differential_unit A, U.unit_comp A,
    (fun B ↦ U.comp_unit B A), ?_⟩
  intro n hn p x i h₀ h₁ hx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  apply U.higher p x i (h₀.trans h₁.symm)
  exact hx.trans (congrArg (fun B : O ↦ Q.ι B B (U.unit B)) h₀).symm

variable (X A Y : O)

omit [CharP K 2] in
private theorem read_first_mem {n : ℕ}
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2)))
    (g : Fin (n + 2) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    readArrow X A Y (0, 1)
        (subword K (BarPaths.letters (label X A Y) (path (n + 2)) x) 0 1) ∈
      (Q.grading X A).piece (g 0) := by
  rw [readArrow, LinearMap.comp_apply, subword_one K _ _ (by omega), letter_ofLetter]
  simpa [BarPaths.letters, BarPaths.edgeIn, BarPaths.edge, path] using
    hx (0 : Fin (n + 2))

omit [CharP K 2] in
private theorem firstCut_pure_mem {N n : ℕ} (hN : n ≤ N)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2)))
    (g : Fin (n + 2) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    firstCut X A Y N (pure X A Y x) ∈
      ((Q.grading X A).tensorProduct (suffixGrading X A Y N)).piece
        ((∑ j, g j) - (n + 2 : ℕ)) := by
  rw [firstCut_pure]
  let z := BarPaths.letters (label X A Y) (path (n + 2)) x
  let B : AInfinityBlock (n + 2) :=
    ⟨⟨n + 1, by omega⟩, ⟨1, by change 1 < n + 2 - (n + 1) + 1; omega⟩⟩
  have htail : subword K z 1 (n + 1) ∈ suffixes X A Y N := by
    have h := right_subword_mem_suffixes (Q := Q) X A Y (n := n + 2) (c := 1)
      (N := N) ⟨by omega, by omega⟩ (by omega) (path (n + 2)) (fun j hj ↦ by
        unfold path suffixPath
        rw [ite_eq_right (by omega : j.val ≠ 0)]) x
    convert h using 1
    dsimp only [z]
    congr 1
  have hword := BarPaths.subword_eq_word (label X A Y) (path (n + 2)) x B (by
    change 0 < n + 1
    omega)
  change subword K z 1 (n + 1) = _ at hword
  have hright : projectSuffixes X A Y N (subword K z 1 (n + 1)) ∈
      (suffixGrading X A Y N).piece
        (JainFirst.HochschildBar.suspDeg (B.innerInputs g) - 1) := by
    have he := congrArg Subtype.val (projectSuffixes_coe X A Y N ⟨_, htail⟩)
    change (projectSuffixes X A Y N (subword K z 1 (n + 1))).val =
      subword K z 1 (n + 1) at he
    change TensorWords.reducedInclusion K _
      (projectSuffixes X A Y N (subword K z 1 (n + 1))).val ∈
        (shiftedWordGrading (Q := Q) X A Y).piece _
    rw [he, hword]
    exact full_word_homogeneous X A Y _ _ _ (B.innerInputs g)
      (BarPaths.innerTuple_mem (label X A Y) _ x g hx B)
  have hinner : B.innerInputs g = fun j : Fin (n + 1) ↦ g j.succ := by
    funext j
    change g ⟨1 + j.val, _⟩ = g j.succ
    congr 1
    exact Fin.ext (by simp; omega)
  have hdegree : g 0 + (JainFirst.HochschildBar.suspDeg (B.innerInputs g) - 1) =
      (∑ j, g j) - (n + 2 : ℕ) := by
    rw [hinner]
    change g 0 + ((∑ j : Fin (n + 1), (g j.succ + 1)) - 1) =
      (∑ j, g j) - (n + 2 : ℕ)
    rw [Fin.sum_univ_succ g]
    simp only [
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 by decide]
    simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    ring_nf
    simp only [show (2 : ZMod 2) = 0 by decide, zero_add]
  rw [← hdegree]
  exact InternalGrading.tmul_mem_tensorProduct (Q.grading X A)
    (suffixGrading X A Y N) (read_first_mem X A Y x g hx) hright

private def finiteFirstCut (N : ℕ) : Chains (Q := Q) X A Y →ₗ[K]
    Q.hom X A ⊗[K] suffixes (Q := Q) X A Y N :=
  DirectSum.toModule K ℕ _ fun n ↦
    if n ≤ N then firstCut X A Y N ∘ₗ DirectSum.lof K ℕ _ n else 0

omit [CharP K 2] in
private theorem finiteFirstCut_pure (N n : ℕ)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    finiteFirstCut X A Y N (pure X A Y x) =
      if n ≤ N then firstCut X A Y N (pure X A Y x) else 0 := by
  simp only [finiteFirstCut, pure, DirectSum.toModule_lof]
  split_ifs <;> rfl

omit [CharP K 2] in
private theorem finiteFirstCut_eq {N : ℕ} (z : Chains (Q := Q) X A Y)
    (hz : z ∈ lengthFiltration X A Y N) :
    finiteFirstCut X A Y N z = firstCut X A Y N z := by
  classical
  have hs := DirectSum.sum_support_of z
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hN : n ≤ N := le_of_not_gt fun h ↦ (DFinsupp.mem_support_iff.mp hn) (hz n h)
  change finiteFirstCut X A Y N (DirectSum.lof K ℕ _ n (z n)) = _
  simp only [finiteFirstCut, DirectSum.toModule_lof, ite_eq_left hN, LinearMap.comp_apply]
  rfl

omit [CharP K 2] in
/-- The first-arrow cut preserves parity on the finite length truncation. -/
theorem firstCut_mem_piece {N : ℕ} {p : ZMod 2} {z : Chains (Q := Q) X A Y}
    (hz : z ∈ chainPiece X A Y p) (hN : z ∈ lengthFiltration X A Y N) :
    firstCut X A Y N z ∈
      ((Q.grading X A).tensorProduct (suffixGrading X A Y N)).piece p := by
  rw [← finiteFirstCut_eq X A Y z hN]
  refine (Submodule.span_le.mpr ?_ : chainPiece X A Y p ≤
    (((Q.grading X A).tensorProduct (suffixGrading X A Y N)).piece p).comap
      (finiteFirstCut X A Y N)) hz
  rintro _ ⟨n, x, g, hx, hg, rfl⟩
  change finiteFirstCut X A Y N (pure X A Y x) ∈
    ((Q.grading X A).tensorProduct (suffixGrading X A Y N)).piece p
  rw [finiteFirstCut_pure]
  split_ifs with h
  · rw [← hg]
    exact firstCut_pure_mem X A Y h x g hx
  · exact Submodule.zero_mem _

omit [CharP K 2] in
/-- A homogeneous suffix basis gives even incoming entries on every finite even bar chain. -/
theorem suffixInput_even {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i))
    {z : Chains (Q := Q) X A Y} (hz : z ∈ chainPiece X A Y 0)
    (hN : z ∈ lengthFiltration X A Y N) (j : Fin l) :
    suffixInput X A Y b z j ∈ (Q.grading X A).piece (s j) :=
  suffixInput_mem_piece X A Y b (suffixGrading X A Y N) s hb z
    (firstCut_mem_piece X A Y hz hN) j

end JainFirst.AInfinityCategory.TwoSidedBar
