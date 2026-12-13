module

public import JainFirst.Unconditional.MovingEndInverse.Models

/-! Recover the parameter in both directions from the target partition and its one nonzero cut. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem merge_columns (j : ι) (P : ℝ →L[ℝ] Y) (col : ι → ℝ →L[ℝ] Y)
    (read write : ι → Y →L[ℝ] Y)
    (hp : (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ Y)
    (hzero : ∀ i, i ≠ j → col i = 0)
    (hc : ∀ i, (col i).comp (parameterCut j i) = (read i).comp P) :
    ∀ i, P.comp (parameterCut j i) = (write i).comp (col i) := by
  intro i
  by_cases hi : i = j
  · subst i
    apply ContinuousLinearMap.ext
    intro t
    have H := DFunLike.congr_fun hp (P t)
    rw [sum_apply] at H
    have h (k : ι) : read k (P t) = col k (parameterCut j k t) :=
      (DFunLike.congr_fun (hc k) t).symm
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,h] at H
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [hzero k hk]; simp)
      (fun hj ↦ (hj (Finset.mem_univ _)).elim)] at H
    simpa only [ContinuousLinearMap.comp_apply,parameterCut_apply,ite_true] using H.symm
  · simp [hzero i hi,parameterCut,hi]


end JainFirst.Unconditional.MovingEndInverse
