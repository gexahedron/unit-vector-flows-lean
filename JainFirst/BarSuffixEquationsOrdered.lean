module

public import JainFirst.BarSuffixEquationsBasis
public import JainFirst.BarSuffixEquationsGrading
public import JainFirst.BarSuffixEquationsCoordinates
import all JainFirst.BarSuffixEquationsGrading
import all JainFirst.BarSuffixEquationsCoordinates
import all JainFirst.ParityBarSuffix

/-!
# Ordered homogeneous bases of finite suffix modules

Reverse the length filtration and insert its cycles between successive terms.
The resulting finite homogeneous filtration gives an ordered basis with a strictly
triangular scalar differential, including in the presence of nonzero unary operations.
-/

public noncomputable section

open TauCeti Module
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

/-- The suffix modules increase with their length cutoff. -/
theorem suffixes_mono : Monotone (suffixes (Q := Q) X A Y) := by
  intro M N hMN
  apply iSup_le
  intro n
  exact le_iSup_of_le (⟨n.val, by have := n.isLt; omega⟩ : Fin (N + 1)) le_rfl

/-- The suffix length filtration, in descending order and with a terminal zero term. -/
def suffixLengthFlag (N n : ℕ) : Submodule K (suffixes (Q := Q) X A Y N) :=
  if n ≤ N then (suffixes X A Y (N - n)).comap (suffixes X A Y N).subtype else ⊥

/-- Reversing the suffix lengths gives a descending filtration. -/
theorem suffixLengthFlag_antitone (N : ℕ) :
    Antitone (suffixLengthFlag (Q := Q) X A Y N) := by
  intro n m hnm
  unfold suffixLengthFlag
  split_ifs with hm hn hn
  · exact Submodule.comap_mono (suffixes_mono X A Y (by omega))
  · omega
  · exact bot_le
  · exact le_rfl

/-- The initial term of the descending suffix length filtration is the whole module. -/
@[simp]
theorem suffixLengthFlag_zero (N : ℕ) : suffixLengthFlag (Q := Q) X A Y N 0 = ⊤ := by
  ext x
  simp [suffixLengthFlag]

/-- After all suffix lengths have been removed, the filtration is zero. -/
@[simp]
theorem suffixLengthFlag_last (N : ℕ) :
    suffixLengthFlag (Q := Q) X A Y N (N + 1) = ⊥ := by
  simp [suffixLengthFlag]

/-- The suffix length filtration is homogeneous for the actual suspended suffix grading. -/
theorem suffixLengthFlag_homogeneous (N n : ℕ) (p : ZMod 2)
    (x : suffixes (Q := Q) X A Y N) (hx : x ∈ suffixLengthFlag X A Y N n) :
    (DirectSum.decompose (suffixGrading X A Y N).piece x p :
      suffixes (Q := Q) X A Y N) ∈ suffixLengthFlag X A Y N n := by
  by_cases hn : n ≤ N
  · rw [suffixLengthFlag, ite_eq_left hn] at hx ⊢
    let M := N - n
    let z : suffixes (Q := Q) X A Y M := ⟨x.val, hx⟩
    let G := suffixGrading (Q := Q) X A Y N
    let H := shiftedWordGrading (Q := Q) X A Y
    let f := suffixFullInclusion (Q := Q) X A Y N
    have hf : TauCeti.LinearMap.IsHomogeneous f G.piece H.piece (0 : ZMod 2) := by
      apply TauCeti.LinearMap.isHomogeneous_def.mpr
      intro q y hy
      simpa only [G, H, f, suffixGrading, Submodule.mem_comap, add_zero] using hy
    have he : f (DirectSum.decompose G.piece x p : suffixes X A Y N) =
        (DirectSum.decompose H.piece (f x) p :
          TensorWords K (BarPaths.Edges (Q := Q) (label X A Y))) := by
      exact (hf.map_decompose p x).trans (congrArg
        (fun q : ZMod 2 ↦ (DirectSum.decompose H.piece (f x) q :
          TensorWords K (BarPaths.Edges (Q := Q) (label X A Y)))) (add_zero p))
    obtain ⟨y, hy⟩ := range_suffixFullInclusion_homogeneous X A Y M p ⟨z, rfl⟩
    have hz : suffixFullInclusion X A Y M z = f x := rfl
    rw [hz] at hy
    have hval : ((DirectSum.decompose G.piece x p : G.piece p) :
        suffixes (Q := Q) X A Y N).val = y.val := by
      apply TensorWords.reducedInclusion_injective K _
      exact he.trans hy.symm
    change ((DirectSum.decompose G.piece x p : G.piece p) :
      suffixes (Q := Q) X A Y N).val ∈ suffixes X A Y M
    rw [hval]
    exact y.property
  · rw [suffixLengthFlag, ite_eq_right hn] at hx ⊢
    rw [(Submodule.mem_bot K).mp hx]
    simp

/-- Deleting the first endomorphism lowers the descending suffix length filtration. -/
theorem stripSuffix_lowers_lengthFlag (N n : ℕ)
    (x : suffixes (Q := Q) X A Y N) (hx : x ∈ suffixLengthFlag X A Y N n) :
    stripSuffix X A Y N x ∈ tensorRight (suffixLengthFlag X A Y N (n + 1)) := by
  classical
  by_cases hn : n ≤ N
  · rw [suffixLengthFlag, ite_eq_left hn] at hx
    let T := tensorRight (M := Q.hom A A) (suffixLengthFlag (Q := Q) X A Y N (n + 1))
    let r := stripSuffix (Q := Q) X A Y N ∘ₗ projectSuffixes X A Y N
    have hle : suffixes (Q := Q) X A Y (N - n) ≤ T.comap r := by
      apply iSup_le
      intro m
      rintro _ ⟨z, rfl⟩
      change r (embedSuffix X A Y m.val z) ∈ T
      induction z using PiTensorProduct.induction_on with
      | smul_tprod a y =>
        simp only [map_smul]
        apply Submodule.smul_mem T a
        let mN : Fin (N + 1) := ⟨m.val, by have := m.isLt; omega⟩
        change stripSuffix X A Y N
          (projectSuffixes X A Y N (suffixPure X A Y mN y).val) ∈ T
        rw [projectSuffixes_coe]
        change firstCutAt X A Y N (1, 1)
          (embedSuffix X A Y m.val (PiTensorProduct.tprod K y)) ∈ T
        rw [embedSuffix_tprod]
        by_cases hm : m.val = 0
        · have hdec : ReducedTensorWords.deconcatenation K _
              (BarPaths.word (label X A Y) (by omega) (suffixPath (m.val + 1)) y) = 0 := by
            rcases m with ⟨m, hm'⟩
            dsimp at hm
            subst m
            rw [BarPaths.word_one, ReducedTensorWords.deconcatenation_ofLetter]
          change TensorProduct.map _ _ _ ∈ T
          rw [hdec, map_zero]
          exact Submodule.zero_mem _
        · have hmpos : 0 < m.val := Nat.pos_of_ne_zero hm
          rw [firstCutAt_word X A Y (by omega) N (1, 1)]
          let z := BarPaths.letters (label X A Y) (suffixPath (m.val + 1)) y
          have htail : ReducedTensorWords.subword K z 1 m.val ∈
              suffixes X A Y (N - (n + 1)) := by
            have h := right_subword_mem_suffixes (Q := Q) X A Y
              (n := m.val + 1) (c := 1) (N := N - (n + 1))
              ⟨by omega, by omega⟩ (by have := m.isLt; omega)
              (suffixPath (m.val + 1)) (fun _ _ ↦ rfl) y
            simpa only [Nat.add_sub_cancel] using h
          have htailN := suffixes_mono (Q := Q) X A Y
            (show N - (n + 1) ≤ N by omega) htail
          have he := congrArg Subtype.val
            (projectSuffixes_coe X A Y N ⟨_, htailN⟩)
          have hright : projectSuffixes X A Y N
              (ReducedTensorWords.subword K z 1 m.val) ∈ suffixLengthFlag X A Y N (n + 1) := by
            rw [suffixLengthFlag, ite_eq_left (by have := m.isLt; omega)]
            change (projectSuffixes X A Y N (ReducedTensorWords.subword K z 1 m.val)).val ∈
              suffixes X A Y (N - (n + 1))
            rwa [he]
          exact Submodule.apply_mem_map₂ (TensorProduct.mk K _ _)
            Submodule.mem_top hright
      | add y z hy hz =>
        simp only [map_add]
        exact Submodule.add_mem T hy hz
    have hx' := hle hx
    change stripSuffix X A Y N (projectSuffixes X A Y N x.val) ∈ T at hx'
    rwa [projectSuffixes_coe] at hx'
  · rw [suffixLengthFlag, ite_eq_right hn] at hx
    rw [(Submodule.mem_bot K).mp hx, map_zero]
    exact Submodule.zero_mem _

section Coaction

variable {V M : Type*} [AddCommMonoid V] [Module K V] [AddCommMonoid M] [Module K M]

/-- A coaction lowering length also lowers the refinement by cycles. -/
theorem coaction_lowers_refinement (L : ℕ → Submodule K V) (hL : Antitone L)
    (d : Module.End K V) (r : V →ₗ[K] M ⊗[K] V)
    (hr : ∀ n x, x ∈ L n → r x ∈ tensorRight (L (n + 1)))
    (n : ℕ) (x : V) (hx : x ∈ squareZeroRefinement L d n) :
    r x ∈ tensorRight (squareZeroRefinement L d (n + 1)) := by
  have hc : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hc with h | h
  · rw [h, squareZeroRefinement_even] at hx
    rw [h, squareZeroRefinement_odd]
    exact tensorRight_mono le_sup_left (hr _ x hx)
  · rw [h, squareZeroRefinement_odd] at hx
    rw [h, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by omega,
      squareZeroRefinement_even]
    exact hr _ x ((sup_le (hL (by omega)) inf_le_left) hx)

end Coaction

variable [CharP K 2] (C : AInfinityCategory Q)

/-- The suffix differential preserves each length term. -/
theorem suffixDifferential_preserves_lengthFlag (N n : ℕ)
    (x : suffixes (Q := Q) X A Y N) (hx : x ∈ suffixLengthFlag X A Y N n) :
    suffixDifferential X A Y C N x ∈ suffixLengthFlag X A Y N n := by
  by_cases hn : n ≤ N
  · rw [suffixLengthFlag, ite_eq_left hn] at hx ⊢
    exact differential_mem_suffixes X A Y C hx
  · rw [suffixLengthFlag, ite_eq_right hn] at hx ⊢
    rw [(Submodule.mem_bot K).mp hx, map_zero]
    exact Submodule.zero_mem _

/-- Finite suffixes have an ordered homogeneous basis adapted to the refined length flag.
In this basis the scalar part of the twisting matrix is strictly triangular. -/
theorem exists_ordered_suffix_basis (N : ℕ) [Module.Finite K (Q.hom A A)]
    [Module.Finite K (Q.hom A Y)] :
    ∃ (l : ℕ) (b : Basis (Fin l) K (suffixes (Q := Q) X A Y N))
      (s : Fin l → ZMod 2) (weight : Fin l → ℕ),
      (∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) ∧ Monotone weight ∧
      (∀ i, 0 < weight i ∧ weight i ≤ 2 * (N + 1)) ∧
      (∀ n x, x ∈ squareZeroRefinement (suffixLengthFlag X A Y N)
        (suffixDifferential X A Y C N) n ↔
          ∀ i, weight i ≤ n → b.repr x i = 0) ∧
      ∀ i j, j ≤ i → suffixScalar C X A Y b i j = 0 := by
  let := finite_suffixes (Q := Q) X A Y N
  obtain ⟨l, b, p, weight, hb, hw, hbound, hmem, htri⟩ :=
    exists_homogeneous_triangular_basis (suffixGrading X A Y N)
      (suffixLengthFlag X A Y N) (suffixLengthFlag_antitone X A Y N)
      (suffixLengthFlag_zero X A Y N) (N + 1) (suffixLengthFlag_last X A Y N)
      (suffixDifferential X A Y C N) (suffixDifferential_square X A Y C N)
      (suffixDifferential_isHomogeneous X A Y C N)
      (suffixDifferential_preserves_lengthFlag X A Y C N)
      (suffixLengthFlag_homogeneous X A Y N)
  refine ⟨l, b, (fun i ↦ -p i), weight, ?_, hw, hbound, hmem, htri⟩
  intro i
  simpa only [neg_neg] using hb i

/-- The actual suffix twisting matrix admits a strictly triangular homogeneous basis.
Only the parity of its entries still requires the degree of the deletion map. -/
theorem exists_triangular_suffixTwisting (N : ℕ) [Module.Finite K (Q.hom A A)]
    [Module.Finite K (Q.hom A Y)] (unit : Q.hom A A) :
    ∃ (l : ℕ) (b : Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (s : Fin l → ZMod 2),
      (∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) ∧
      ∀ i j, j ≤ i → suffixTwisting X A Y C b unit i j = 0 := by
  obtain ⟨l, b, s, weight, hb, hw, hpos, hmem, hd⟩ := exists_ordered_suffix_basis X A Y C N
  refine ⟨l, b, s, hb, fun i j hji ↦ ?_⟩
  rw [suffixTwisting_eq, hd i j hji, zero_smul, zero_add]
  exact coaction_triangular_of_lowers_filtration b _ weight hw (fun i ↦ (hpos i).1) hmem
    (stripSuffix X A Y N)
    (coaction_lowers_refinement (suffixLengthFlag X A Y N)
      (suffixLengthFlag_antitone X A Y N) (suffixDifferential X A Y C N)
      (stripSuffix X A Y N) (stripSuffix_lowers_lengthFlag X A Y N)) i j hji

end JainFirst.AInfinityCategory.TwoSidedBar
