module

public import JainFirst.DiscRiemannRoch
public import JainFirst.PolygonFredholmExcision
public import Mathlib.Data.ZMod.Basic
import all JainFirst.DiscSplit
import all JainFirst.DiscSobolev
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dual split cap models and their parity

The dual twist of `k` is `-k - 1`, coordinate by coordinate. Disc Riemann--Roch
computes the two operator indices and proves that they add to the rank. In particular,
the dual cap degree differs by the rank in `ℤ/2`. This calculation is valid for every
integer twist, including negative twists; surjectivity is not required.

Compact comparison with these concrete operators transports both normalizations.
Identifying a manifold chord with a half-disc cap problem, and identifying the frozen
`FloerGeometry.degree` with the resulting parity, remain geometric obligations.
-/

public noncomputable section

open Module TauCeti
open scoped BigOperators ENNReal NNReal

namespace JainFirst.ChordCap

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι]

/-- The twist of the dual split cap, with its one-half-turn coordinate correction. -/
def dualTwist (k : ι → ℤ) : ι → ℤ := fun i ↦ -k i - 1

omit [Fintype ι] in
/-- Dualizing a split cap twice recovers its original twist. -/
@[simp]
theorem dualTwist_dualTwist (k : ι → ℤ) : dualTwist (dualTwist k) = k := by
  funext i
  simp [dualTwist]

/-- The degree of a split cap is the real Fredholm index reduced modulo two. -/
def splitCapDegree (k : ι → ℤ) : ZMod 2 :=
  ((Fintype.card ι : ℤ) + ∑ i, k i : ℤ)

/-- The two dual split cap degrees differ by the complex rank. -/
theorem splitCapDegree_dualTwist (k : ι → ℤ) :
    splitCapDegree (dualTwist k) = splitCapDegree k + Fintype.card ι := by
  have hd : (Fintype.card ι : ℤ) + ∑ i, dualTwist k i = -(∑ i, k i) := by
    simp only [dualTwist, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  change (((Fintype.card ι : ℤ) + ∑ i, dualTwist k i : ℤ) : ZMod 2) = _
  rw [hd]
  simp only [splitCapDegree, Int.cast_add, Int.cast_natCast, Int.cast_neg,
    ZMod.neg_eq_self_mod_two]
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination -(Fintype.card ι : ZMod 2) * htwo

/-- The cap block at the output is dual; the remaining blocks are the input caps. -/
def polygonCapTwist {n : ℕ} (input : Fin n → ι → ℤ) (output : ι → ℤ) :
    (Fin (n + 1) × ι) → ℤ :=
  fun q ↦ Fin.cases (dualTwist output q.2) (fun j ↦ input j q.2) q.1

/-- The entire split cap model has the sum of the input degrees and the dual output degree.
The extra rank is derived from the dual twist rather than imposed as a normalization. -/
theorem splitCapDegree_polygonCapTwist {n : ℕ} (input : Fin n → ι → ℤ)
    (output : ι → ℤ) :
    splitCapDegree (polygonCapTwist input output) =
      (Fintype.card ι : ZMod 2) + splitCapDegree output + ∑ j, splitCapDegree (input j) := by
  have hsplit : splitCapDegree (polygonCapTwist input output) =
      splitCapDegree (dualTwist output) + ∑ j, splitCapDegree (input j) := by
    simp only [splitCapDegree, polygonCapTwist, Fintype.card_prod, Fintype.card_fin,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsplit, splitCapDegree_dualTwist]
  abel

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- Riemann--Roch computes the input cap parity with no numerical index hypothesis. -/
theorem splitCap_index_mod_two (k : ι → ℤ) :
    ((DiscSobolev.splitBoundaryDbarL hp k).index : ZMod 2) = splitCapDegree k := by
  rw [(DiscSobolev.splitBoundaryDbarL_isFredholm_index hp k).2]
  simp [splitCapDegree]

/-- The dual split cap has the output normalization, including the rank correction. -/
theorem dualSplitCap_index_mod_two (k : ι → ℤ) :
    ((DiscSobolev.splitBoundaryDbarL hp (dualTwist k)).index : ZMod 2) =
      splitCapDegree k + Fintype.card ι := by
  rw [splitCap_index_mod_two, splitCapDegree_dualTwist]

/-- The actual two split operators are Fredholm and their integer indices add to the rank. -/
theorem splitCap_dual_index (k : ι → ℤ) :
    (DiscSobolev.splitBoundaryDbarL hp k).IsFredholm ∧
      (DiscSobolev.splitBoundaryDbarL hp (dualTwist k)).IsFredholm ∧
      (DiscSobolev.splitBoundaryDbarL hp k).index +
        (DiscSobolev.splitBoundaryDbarL hp (dualTwist k)).index = Fintype.card ι := by
  obtain ⟨h, hi⟩ := DiscSobolev.splitBoundaryDbarL_isFredholm_index hp k
  obtain ⟨hdual, hidual⟩ :=
    DiscSobolev.splitBoundaryDbarL_isFredholm_index hp (dualTwist k)
  refine ⟨h, hdual, ?_⟩
  rw [hi, hidual]
  simp only [dualTwist, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private theorem index_prodMap_of_isFredholm {B F B' F' : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup B'] [NormedSpace ℝ B']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (T : B →L[ℝ] F) (S : B' →L[ℝ] F') (hT : T.IsFredholm) (hS : S.IsFredholm) :
    (T.prodMap S).index = T.index + S.index := by
  have := hT.finite_ker
  have := hT.finite_coker
  have := hS.finite_ker
  have := hS.finite_coker
  exact ContinuousLinearMap.index_prodMap T S

/-- The direct sum of the actual dual split cap operators has index equal to the rank. -/
theorem splitCap_pair_isFredholm_index (k : ι → ℤ) :
    ((DiscSobolev.splitBoundaryDbarL hp k).prodMap
      (DiscSobolev.splitBoundaryDbarL hp (dualTwist k))).IsFredholm ∧
      ((DiscSobolev.splitBoundaryDbarL hp k).prodMap
        (DiscSobolev.splitBoundaryDbarL hp (dualTwist k))).index = Fintype.card ι := by
  obtain ⟨h, hdual, hi⟩ := splitCap_dual_index hp k
  exact ⟨h.prodMap hdual, (index_prodMap_of_isFredholm _ _ h hdual).trans hi⟩

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded compact comparison with a concrete split cap computes its degree. -/
theorem index_mod_two_of_split_comparison (T : B →L[ℝ] F) (k : ι → ℤ)
    (e : B ≃L[ℝ] DiscSobolev.boundarySubmodule hp id
      (DiscSobolev.splitRotatingPlanes k))
    (f : F ≃L[ℝ] DiscSobolev.DiscLp (ι → ℂ) p)
    (herror : IsCompactOperator (f.toContinuousLinearMap.comp T -
      (DiscSobolev.splitBoundaryDbarL hp k).comp e.toContinuousLinearMap)) :
    T.IsFredholm ∧ (T.index : ZMod 2) = splitCapDegree k := by
  obtain ⟨h, hi⟩ := PolygonFredholm.fredholm_index_of_compact_comparison T
    (DiscSobolev.splitBoundaryDbarL hp k) e f
    (DiscSobolev.splitBoundaryDbarL_isFredholm_index hp k).1 herror
  exact ⟨h, by rw [hi, splitCap_index_mod_two]⟩

/-- A compact comparison with the dual split cap computes the output degree. -/
theorem index_mod_two_of_dual_split_comparison (T : B →L[ℝ] F) (k : ι → ℤ)
    (e : B ≃L[ℝ] DiscSobolev.boundarySubmodule hp id
      (DiscSobolev.splitRotatingPlanes (dualTwist k)))
    (f : F ≃L[ℝ] DiscSobolev.DiscLp (ι → ℂ) p)
    (herror : IsCompactOperator (f.toContinuousLinearMap.comp T -
      (DiscSobolev.splitBoundaryDbarL hp (dualTwist k)).comp e.toContinuousLinearMap)) :
    T.IsFredholm ∧ (T.index : ZMod 2) = splitCapDegree k + Fintype.card ι := by
  obtain ⟨h, hi⟩ := index_mod_two_of_split_comparison hp T (dualTwist k) e f herror
  exact ⟨h, hi.trans (splitCapDegree_dualTwist k)⟩

end JainFirst.ChordCap
