module

public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Native.BlockF2FiniteParametrix

/-! Compact two-sided patching when the known operators on the two ends are
Fredholm and onto, rather than invertible. Their finite-dimensional kernels
contribute an explicit compact term on the source side. -/

@[expose] public noncomputable section

open ContinuousLinearMap

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {ι X Y : Type} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem isCompactOperator_leftDefect_of_rightInverse
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (hD : D.IsFredholm)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y) :
    IsCompactOperator (Q.comp D - ContinuousLinearMap.id ℝ X) := by
  let L := Q.comp D - ContinuousLinearMap.id ℝ X
  have hL (x : X) : L x ∈ D.ker := by
    change D (Q (D x) - x) = 0
    rw [map_sub]
    have h := DFunLike.congr_fun hQ (D x)
    change D (Q (D x)) = D x at h
    rw [h, sub_self]
  let K := L.codRestrict D.ker hL
  let : FiniteDimensional ℝ D.ker := hD.finite_ker
  have hc : IsCompactOperator (ContinuousLinearMap.id ℝ D.ker) := by
    change IsCompactOperator (_root_.id : D.ker → D.ker)
    exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have he : L = (D.ker.subtypeL).comp ((ContinuousLinearMap.id ℝ D.ker).comp K) := by
    ext1 x
    rfl
  change IsCompactOperator L
  rw [he]
  exact (hc.comp_clm K).clm_comp D.ker.subtypeL

/-- Literal two-sided compact patching. The right inverses and the local
Fredholm hypotheses refer to the same fixed operators; no index is assumed
for the operator to be patched. -/
theorem isFredholm_of_finite_sameSource_patches
    (D : X →L[ℝ] Y) (D₀ : ι → X →L[ℝ] Y)
    (hF : ∀ i, (D₀ i).IsFredholm)
    (Q₀ : ι → Y →L[ℝ] X)
    (hQ₀ : ∀ i, (D₀ i).comp (Q₀ i) = ContinuousLinearMap.id ℝ Y)
    (A B : ι → X →L[ℝ] X) (A' B' : ι → Y →L[ℝ] Y)
    (hS : (∑ i, (B i).comp (A i)) = ContinuousLinearMap.id ℝ X)
    (hT : (∑ i, (B' i).comp (A' i)) = ContinuousLinearMap.id ℝ Y)
    (hIn : ∀ i, IsCompactOperator ((D₀ i).comp (A i) - (A' i).comp D))
    (hOut : ∀ i, IsCompactOperator (D.comp (B i) - (B' i).comp (D₀ i))) :
    D.IsFredholm := by
  classical
  let Q : Y →L[ℝ] X := ∑ i, (B i).comp ((Q₀ i).comp (A' i))
  let L (i : ι) := (D₀ i).comp (A i) - (A' i).comp D
  let R (i : ι) := D.comp (B i) - (B' i).comp (D₀ i)
  let K (i : ι) := (Q₀ i).comp (D₀ i) - ContinuousLinearMap.id ℝ X
  have hK (i : ι) : IsCompactOperator (K i) :=
    isCompactOperator_leftDefect_of_rightInverse (D₀ i) (Q₀ i) (hF i) (hQ₀ i)
  have hLeft : Q.comp D - ContinuousLinearMap.id ℝ X =
      ∑ i, (-((B i).comp ((Q₀ i).comp (L i))) + (B i).comp ((K i).comp (A i))) := by
    rw [← hS]
    ext1 x
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply, neg_apply, add_apply,
      ← Finset.sum_sub_distrib, Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, K, sub_apply, ContinuousLinearMap.comp_apply, map_sub, id_apply]
    abel
  have hRight : D.comp Q - ContinuousLinearMap.id ℝ Y =
      ∑ i, (R i).comp ((Q₀ i).comp (A' i)) := by
    rw [← hT]
    ext1 x
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Q, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := DFunLike.congr_fun (hQ₀ i) (A' i x)
    change D₀ i (Q₀ i (A' i x)) = A' i x at h
    simp only [R, sub_apply, ContinuousLinearMap.comp_apply, h]
  have hLeftC : IsCompactOperator (Q.comp D - ContinuousLinearMap.id ℝ X) := by
    rw [hLeft]
    exact isCompactOperator_sum_clm Finset.univ _ fun i _ ↦
      ((((hIn i).clm_comp (Q₀ i)).clm_comp (B i)).neg).add
        (((hK i).comp_clm (A i)).clm_comp (B i))
  have hRightC : IsCompactOperator (D.comp Q - ContinuousLinearMap.id ℝ Y) := by
    rw [hRight]
    exact isCompactOperator_sum_clm Finset.univ _ fun i _ ↦
      (hOut i).comp_clm ((Q₀ i).comp (A' i))
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hLeftC hRightC

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
