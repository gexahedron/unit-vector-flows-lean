module

public import JainFirst.BarSuffixEquationsGrading
public import JainFirst.BarSuffixEquationsDegrees
public import JainFirst.BarSuffixEquationsOrdered
import all JainFirst.BarSuffixEquationsGrading
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths
import all JainFirst.ParityTwoSidedBar
import all JainFirst.CurvedAInfinity
import all JainFirst.HochschildBarGrading

/-!
# Parity of first-letter deletion

Deleting the first endomorphism is a map of degree one from suffixes to the tensor
product of the unshifted endomorphism module and the suffix module. Together with
the ordered basis this gives the degree of the actual suffix twisting matrix.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

private theorem read_endo_mem {e : Fin 3 × Fin 3} (he : e = (1, 1)) (p : ZMod 2)
    (x : BarPaths.EdgeHom (Q := Q) (label X A Y) e)
    (hx : x ∈ (Q.grading (label X A Y e.1) (label X A Y e.2)).piece p) :
    BarPaths.edgeIn (label X A Y) e x (1, 1) ∈ (Q.grading A A).piece p := by
  subst e
  simpa [BarPaths.edgeIn, label] using hx

private theorem stripSuffix_pure_mem {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1)))
    (g : Fin (n.val + 1) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    stripSuffix X A Y N (suffixPure X A Y n x) ∈
      ((Q.grading A A).tensorProduct (suffixGrading X A Y N)).piece
        (JainFirst.HochschildBar.suspDeg g - 1 + 1) := by
  change firstCutAt X A Y N (1, 1)
    (embedSuffix X A Y n.val (PiTensorProduct.tprod K x)) ∈
      ((Q.grading A A).tensorProduct (suffixGrading X A Y N)).piece
        (JainFirst.HochschildBar.suspDeg g - 1 + 1)
  rw [embedSuffix_tprod]
  by_cases hn : n.val = 0
  · have hdec : deconcatenation K _
        (BarPaths.word (label X A Y) (by omega) (suffixPath (n.val + 1)) x) = 0 := by
      rcases n with ⟨n, hN⟩
      dsimp at hn
      subst n
      rw [BarPaths.word_one, deconcatenation_ofLetter]
    change TensorProduct.map (readArrow X A Y (1, 1)) (projectSuffixes X A Y N)
      (deconcatenation K _ (BarPaths.word (label X A Y) (by omega)
        (suffixPath (n.val + 1)) x)) ∈
          ((Q.grading A A).tensorProduct (suffixGrading X A Y N)).piece
            (JainFirst.HochschildBar.suspDeg g - 1 + 1)
    rw [hdec, map_zero]
    exact Submodule.zero_mem _
  · have hnpos : 0 < n.val := Nat.pos_of_ne_zero hn
    rw [firstCutAt_word X A Y (by omega) N (1, 1)]
    let z := BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x
    let B : AInfinityBlock (n.val + 1) :=
      ⟨⟨n.val, by omega⟩, ⟨1, by change 1 < n.val + 1 - n.val + 1; omega⟩⟩
    have hfirst : readArrow X A Y (1, 1) (subword K z 0 1) ∈
        (Q.grading A A).piece (g 0) := by
      rw [readArrow, LinearMap.comp_apply, subword_one K _ z (by omega), letter_ofLetter]
      change BarPaths.edgeIn (label X A Y)
        (BarPaths.edge (suffixPath (n.val + 1)) (0 : Fin (n.val + 1))) (x 0) (1, 1) ∈
          (Q.grading A A).piece (g 0)
      apply read_endo_mem X A Y _ (g 0) (x 0) (hx 0)
      have hnzero : n ≠ 0 := fun h ↦ hn (congrArg Fin.val h)
      simp [BarPaths.edge, suffixPath, hnzero]
    have htail : subword K z 1 n.val ∈ suffixes X A Y N := by
      have h := right_subword_mem_suffixes (Q := Q) X A Y (n := n.val + 1) (c := 1)
        (N := N) ⟨by omega, by omega⟩ (by have := n.isLt; omega)
        (suffixPath (n.val + 1)) (fun _ _ ↦ rfl) x
      simpa only [Nat.add_sub_cancel] using h
    have hword := BarPaths.subword_eq_word (label X A Y) (suffixPath (n.val + 1)) x B hnpos
    change subword K z 1 n.val = _ at hword
    have hright : projectSuffixes X A Y N (subword K z 1 n.val) ∈
        (suffixGrading X A Y N).piece (JainFirst.HochschildBar.suspDeg (B.innerInputs g) - 1) := by
      have he := congrArg Subtype.val (projectSuffixes_coe X A Y N ⟨_, htail⟩)
      change (projectSuffixes X A Y N (subword K z 1 n.val)).val = subword K z 1 n.val at he
      change TensorWords.reducedInclusion K _
        (projectSuffixes X A Y N (subword K z 1 n.val)).val ∈
          (shiftedWordGrading (Q := Q) X A Y).piece
            (JainFirst.HochschildBar.suspDeg (B.innerInputs g) - 1)
      rw [he, hword]
      exact full_word_homogeneous X A Y hnpos _ _ (B.innerInputs g)
        (BarPaths.innerTuple_mem (label X A Y) _ x g hx B)
    have hinner : B.innerInputs g = fun j : Fin n.val ↦ g j.succ := by
      funext j
      change g ⟨1 + j.val, _⟩ = g j.succ
      congr 1
      exact Fin.ext (by simp; omega)
    have hdeg : g 0 + (JainFirst.HochschildBar.suspDeg (B.innerInputs g) - 1) =
        JainFirst.HochschildBar.suspDeg g - 1 + 1 := by
      rw [hinner]
      simp only [JainFirst.HochschildBar.suspDeg, Fin.sum_univ_succ,
        sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
      calc
        _ = g 0 + (∑ j : Fin n.val, (g j.succ + 1)) + 1 := by abel
        _ = g 0 + (∑ j : Fin n.val, (g j.succ + 1)) + (1 + 1 + 1) := by
          congr 1
        _ = _ := by abel
    simpa only [Nat.add_sub_cancel, hdeg] using
      InternalGrading.tmul_mem_tensorProduct (Q.grading A A) (suffixGrading X A Y N)
        hfirst hright

set_option maxHeartbeats 800000 in
/-- First-letter deletion raises total parity by one. -/
theorem stripSuffix_isHomogeneous (N : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (stripSuffix (Q := Q) X A Y N)
      (suffixGrading X A Y N).piece
      ((Q.grading A A).tensorProduct (suffixGrading X A Y N)).piece (1 : ZMod 2) := by
  refine homogeneous_of_span (K := K) (suffixGrading (Q := Q) X A Y N)
    ((Q.grading A A).tensorProduct (suffixGrading X A Y N)) (stripSuffix X A Y N) 1
    (homogeneousSuffixes X A Y N) (span_homogeneousSuffixes X A Y N) ?_
  rintro z ⟨n, x, g, hx, rfl⟩
  exact ⟨_, suffixPure_mem_suffixGrading X A Y n x g hx,
    stripSuffix_pure_mem X A Y n x g hx⟩

variable [CharP K 2] (C : AInfinityCategory Q)

/-- Every homogeneous suffix basis gives the specified degree of the actual twisting entries. -/
theorem suffixTwisting_degree {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i))
    (unit : Q.hom A A) (hunit : unit ∈ (Q.grading A A).piece 0) (i j : Fin l) :
    suffixTwisting X A Y C b unit i j ∈ (Q.grading A A).piece (1 + s j - s i) :=
  suffixTwisting_mem_piece C X A Y b (suffixGrading X A Y N) s hb unit hunit
    (suffixDifferential_isHomogeneous X A Y C N) (stripSuffix_isHomogeneous X A Y N) i j

/-- A finite suffix module has a homogeneous basis in which the actual twisting entries are
strictly triangular and have exactly the degrees required in `SuffixEquations`. -/
theorem exists_ordered_suffix_twisting (N : ℕ) [Module.Finite K (Q.hom A A)]
    [Module.Finite K (Q.hom A Y)] (unit : Q.hom A A)
    (hunit : unit ∈ (Q.grading A A).piece 0) :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
      (s : Fin l → ZMod 2),
      (∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) ∧
      (∀ i j, j ≤ i → suffixTwisting X A Y C b unit i j = 0) ∧
      ∀ i j, suffixTwisting X A Y C b unit i j ∈
        (Q.grading A A).piece (1 + s j - s i) := by
  obtain ⟨l, b, s, hb, htri⟩ := exists_triangular_suffixTwisting X A Y C N unit
  exact ⟨l, b, s, hb, htri, suffixTwisting_degree X A Y C b s hb unit hunit⟩

end JainFirst.AInfinityCategory.TwoSidedBar
