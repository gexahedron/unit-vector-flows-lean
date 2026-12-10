module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Reverse cut estimates for a continuation breaking

The continuation component has no kernel direction and its autonomous end
has at most one.  A true source partition and small reverse commutators
then rule out any additional kernel direction of the glued operator.

The cuts below act on the original normed source spaces.  Correcting each
cut by its supplied local right inverse lands in the corresponding local
kernel.  If all these corrected cuts vanish, the exact source partition
and the reverse error bound force the original vector to vanish.  This
constructs the kernel injection rather than assuming a gluing index or a
dimension bound for the full operator.  The finite-patch formulation also
allows a separate invertible middle patch when a native realization uses
one; the one-direction conclusion is the same.
-/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {ι X Y : Type} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {localSource localTarget : ι → Type}
  [∀ i, NormedAddCommGroup (localSource i)] [∀ i, NormedSpace ℝ (localSource i)]
  [∀ i, NormedAddCommGroup (localTarget i)] [∀ i, NormedSpace ℝ (localTarget i)]

/-- Corrected source cuts inject the actual full kernel into the local
kernels.  The only smallness assumption is the operator norm of the
reverse cut commutators, weighted by the original patch and inverse norms.
No Fredholm or kernel-dimension assumption on the full operator is used. -/
theorem kernel_cut_injective
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut : ∀ i, X →L[ℝ] localSource i) (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hPartition : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (error : ι → ℝ)
    (hReverse : ∀ i, ‖(localD i).comp (cut i) - (targetCut i).comp D‖ ≤ error i)
    (hSmall : (∑ i, ‖put i‖ * (‖localInverse i‖ * error i)) < 1) :
    ∃ K : D.ker →ₗ[ℝ] (∀ i, (localD i).ker), Injective K := by
  classical
  let op (i : ι) := (localD i).comp (cut i)
  let corrected (i : ι) := cut i - (localInverse i).comp (op i)
  have hInto (i : ι) (x : X) : corrected i x ∈ (localD i).ker := by
    change localD i (cut i x - localInverse i (op i x)) = 0
    have h := DFunLike.congr_fun (hInverse i) (op i x)
    change localD i (localInverse i (op i x)) = op i x at h
    rw [map_sub, h]
    exact sub_self _
  let K (i : ι) : D.ker →L[ℝ] (localD i).ker :=
    ((corrected i).codRestrict _ (hInto i)).comp D.ker.subtypeL
  let F : D.ker →ₗ[ℝ] (∀ i, (localD i).ker) :=
    LinearMap.pi (fun i ↦ (K i).toLinearMap)
  refine ⟨F, ?_⟩
  intro x₀ y₀ hxy
  apply sub_eq_zero.mp
  let x := x₀ - y₀
  have hx : F x = 0 := by
    change F (x₀ - y₀) = 0
    rw [map_sub, hxy, sub_self]
  change x = 0
  have hStep (i : ι) : cut i x.val = localInverse i (op i x.val) := by
    have h := congrArg (fun y : ∀ i, (localD i).ker ↦ (y i).val) hx
    change cut i x.val - localInverse i (op i x.val) = 0 at h
    exact sub_eq_zero.mp h
  have hSum : x.val = ∑ i, put i (cut i x.val) := by
    have h := DFunLike.congr_fun hPartition x.val
    simpa only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using h.symm
  have hLocal (i : ι) : ‖op i x.val‖ ≤ error i * ‖x.val‖ := by
    let Err := op i - (targetCut i).comp D
    have hNorm : ‖Err‖ ≤ error i := hReverse i
    have hEq : Err x.val = op i x.val := by
      change op i x.val - targetCut i (D x.val) = op i x.val
      rw [show D x.val = 0 from x.property, map_zero, sub_zero]
    rw [← hEq]
    exact (Err.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hBound : ‖x.val‖ ≤ (∑ i, ‖put i‖ * (‖localInverse i‖ * error i)) * ‖x.val‖ := by
    calc
      ‖x.val‖ = ‖∑ i, put i (cut i x.val)‖ := congrArg norm hSum
      _ ≤ ∑ i, ‖put i (cut i x.val)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖put i‖ * (‖localInverse i‖ * error i)) * ‖x.val‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [hStep i]
        calc
          _ ≤ ‖put i‖ * ‖localInverse i (op i x.val)‖ := (put i).le_opNorm _
          _ ≤ ‖put i‖ * (‖localInverse i‖ * (error i * ‖x.val‖)) :=
            mul_le_mul_of_nonneg_left
              (((localInverse i).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hLocal i)
                  (ContinuousLinearMap.opNorm_nonneg (localInverse i))))
              (ContinuousLinearMap.opNorm_nonneg (put i))
          _ = _ := by ring
      _ = _ := by rw [Finset.sum_mul]
  have hNormZero : ‖x.val‖ = 0 := by
    have hNonneg := norm_nonneg x.val
    nlinarith only [hBound, hSmall, hNonneg]
  apply Subtype.ext
  exact norm_eq_zero.mp hNormZero

/-- The constructed cut injection proves finite dimensionality and the
sum bound from the local kernels, at the same original norms and source
partition. -/
theorem kernel_finite_finrank_le_local_sum
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut : ∀ i, X →L[ℝ] localSource i) (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hPartition : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (error : ι → ℝ)
    (hReverse : ∀ i, ‖(localD i).comp (cut i) - (targetCut i).comp D‖ ≤ error i)
    (hSmall : (∑ i, ‖put i‖ * (‖localInverse i‖ * error i)) < 1)
    (hFinite : ∀ i, FiniteDimensional ℝ (localD i).ker) :
    FiniteDimensional ℝ D.ker ∧
      Module.finrank ℝ D.ker ≤ ∑ i, Module.finrank ℝ (localD i).ker := by
  obtain ⟨K, hK⟩ :=
    kernel_cut_injective D localD cut put targetCut localInverse hInverse hPartition error hReverse hSmall
  let : ∀ i, FiniteDimensional ℝ (localD i).ker := hFinite
  let : ∀ i, Module.Free ℝ (localD i).ker := fun i ↦ Module.Free.of_divisionRing ℝ (localD i).ker
  refine ⟨FiniteDimensional.of_injective K hK, ?_⟩
  exact (LinearMap.finrank_le_finrank_of_injective hK).trans_eq
    (Module.finrank_pi_fintype ℝ)

/-- A continuation component of kernel rank zero and one autonomous
component of rank at most one give the actual full-kernel bound one.
Additional invertible patches are allowed.  The distinguished end is
retained, and the full-kernel estimate is derived from the reverse cuts. -/
theorem kernel_finite_finrank_le_one_of_single_local_direction
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut : ∀ i, X →L[ℝ] localSource i) (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hPartition : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (error : ι → ℝ)
    (hReverse : ∀ i, ‖(localD i).comp (cut i) - (targetCut i).comp D‖ ≤ error i)
    (hSmall : (∑ i, ‖put i‖ * (‖localInverse i‖ * error i)) < 1)
    (hFinite : ∀ i, FiniteDimensional ℝ (localD i).ker)
    (endIndex : ι) (hEnd : Module.finrank ℝ (localD endIndex).ker ≤ 1)
    (hOther : ∀ i, i ≠ endIndex → Module.finrank ℝ (localD i).ker = 0) :
    FiniteDimensional ℝ D.ker ∧ Module.finrank ℝ D.ker ≤ 1 := by
  classical
  obtain ⟨hFiniteD, hRank⟩ := kernel_finite_finrank_le_local_sum
    D localD cut put targetCut localInverse hInverse hPartition error hReverse hSmall hFinite
  refine ⟨hFiniteD, hRank.trans ?_⟩
  have hSum : (∑ i, Module.finrank ℝ (localD i).ker) =
      Module.finrank ℝ (localD endIndex).ker := by
    apply Finset.sum_eq_single endIndex
    · intro i _ hi
      exact hOther i hi
    · intro h
      exact (h (Finset.mem_univ endIndex)).elim
  exact hSum.le.trans hEnd

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_cut_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_cut_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_local_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_local_sum

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_one_of_single_local_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_one_of_single_local_direction
