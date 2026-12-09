module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Joining finitely many inverses by two partitions

The inverse on each patch is sandwiched between the localized source and
target maps. The two global errors are the corresponding finite sums of
localized intertwining defects.
-/

public noncomputable section

open scoped BigOperators

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem isCompactOperator_sum_clm {ι X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : Finset ι) (K : ι → X →L[ℝ] Y)
    (hK : ∀ i ∈ s, IsCompactOperator (K i)) :
    IsCompactOperator ((∑ i ∈ s, K i) : X →L[ℝ] Y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (⇑(0 : X →L[ℝ] Y) : X → Y) = (0 : X → Y) := funext fun x ↦ by simp
    rw [Finset.sum_empty, hzero]
    exact isCompactOperator_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hK i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)))

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X' : ι → Type}
  [∀ i, NormedAddCommGroup (X' i)] [∀ i, NormedSpace ℝ (X' i)]

/-- Explicit two-sided parametrix from model inverses, exact partitions and compact
local commutators. The local source spaces may have different trace conditions. -/
theorem finiteStripParametrix_compact_defects (D : X →L[ℝ] Y)
    (E : ∀ i, X' i ≃L[ℝ] Y)
    (A : ∀ i, X →L[ℝ] X' i) (B : ∀ i, X' i →L[ℝ] X)
    (A' B' : ι → Y →L[ℝ] Y)
    (hsource : (∑ i, (B i).comp (A i)) = ContinuousLinearMap.id ℝ X)
    (htarget : (∑ i, (B' i).comp (A' i)) = ContinuousLinearMap.id ℝ Y)
    (hin : ∀ i, IsCompactOperator
      ((E i).toContinuousLinearMap.comp (A i) - (A' i).comp D))
    (hout : ∀ i, IsCompactOperator
      (D.comp (B i) - (B' i).comp (E i).toContinuousLinearMap)) :
    let Q := ∑ i, (B i).comp ((E i).symm.toContinuousLinearMap.comp (A' i))
    IsCompactOperator (Q.comp D - ContinuousLinearMap.id ℝ X) ∧
      IsCompactOperator (D.comp Q - ContinuousLinearMap.id ℝ Y) := by
  let Q := ∑ i, (B i).comp ((E i).symm.toContinuousLinearMap.comp (A' i))
  let L := fun i ↦ (E i).toContinuousLinearMap.comp (A i) - (A' i).comp D
  let R := fun i ↦ D.comp (B i) - (B' i).comp (E i).toContinuousLinearMap
  have hleft : Q.comp D - ContinuousLinearMap.id ℝ X =
      ∑ i, - (B i).comp ((E i).symm.toContinuousLinearMap.comp (L i)) := by
    rw [← hsource]
    ext1 x
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ← Finset.sum_sub_distrib, Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_sub, ContinuousLinearEquiv.symm_apply_apply]
    abel
  have hright : D.comp Q - ContinuousLinearMap.id ℝ Y =
      ∑ i, (R i).comp ((E i).symm.toContinuousLinearMap.comp (A' i)) := by
    rw [← htarget]
    ext1 x
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Q, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [R, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  change IsCompactOperator (Q.comp D - ContinuousLinearMap.id ℝ X) ∧
    IsCompactOperator (D.comp Q - ContinuousLinearMap.id ℝ Y)
  rw [hleft, hright]
  exact ⟨isCompactOperator_sum_clm Finset.univ (fun i ↦
    - (B i).comp ((E i).symm.toContinuousLinearMap.comp (L i))) (fun i _ ↦
    (((hin i).clm_comp (E i).symm.toContinuousLinearMap).clm_comp (B i)).neg),
    isCompactOperator_sum_clm Finset.univ (fun i ↦
      (R i).comp ((E i).symm.toContinuousLinearMap.comp (A' i)))
      (fun i _ ↦ (hout i).comp_clm ((E i).symm.toContinuousLinearMap.comp (A' i)))⟩

end JainFirst.Native.Slice.Block
