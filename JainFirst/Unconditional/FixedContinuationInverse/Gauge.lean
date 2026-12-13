module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import JainFirst.Unconditional.MovingEndInverse.Gauge

/-! Transport the inverse through the original weighted source and target gauges. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def HasFixedInverse (l : X →L[ℝ] ℝ) (D : X →L[ℝ] Y) (M : ℝ) : Prop :=
  ∃ e : l.ker ≃L[ℝ] Y,
    e.toContinuousLinearMap = D.comp l.ker.subtypeL ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M

theorem gauge_fixed (G : X ≃L[ℝ] U) (T : Y ≃L[ℝ] Y) (l : X →L[ℝ] ℝ)
    (D : X →L[ℝ] Y) (D₀ : U →L[ℝ] Y)
    (h : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp D)
    {B C M : ℝ} (hb : ‖G.symm.toContinuousLinearMap‖ ≤ B) (hc : ‖T.toContinuousLinearMap‖ ≤ C)
    (hinv : HasFixedInverse (pulledPhase G l) D₀ M) :
    HasFixedInverse l D (B * (M * C)) := by
  obtain ⟨e,he,hm⟩ := hinv
  let F := kernelGauge G l
  let E := (F.trans e).trans T.symm
  have hb' : 0 ≤ B := (norm_nonneg _).trans hb
  have hn : ‖F.symm.toContinuousLinearMap‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ hb' ?_
    intro x
    exact (G.symm.toContinuousLinearMap.le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  refine ⟨E,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change T.symm (e.toContinuousLinearMap (F x)) = D x.val
    rw [he]
    change T.symm (D₀ (G x.val)) = _
    rw [show D₀ (G x.val) = T (D x.val) from DFunLike.congr_fun h x.val,T.symm_apply_apply]
  · have hm' : 0 ≤ M := (norm_nonneg e.symm.toContinuousLinearMap).trans hm
    change ‖F.symm.toContinuousLinearMap.comp
      (e.symm.toContinuousLinearMap.comp T.toContinuousLinearMap)‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hn ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hm hc (norm_nonneg _) hm')) (norm_nonneg _) hb')

end JainFirst.Unconditional.FixedContinuationInverse
