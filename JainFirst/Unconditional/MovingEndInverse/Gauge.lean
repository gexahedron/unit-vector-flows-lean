module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import JainFirst.Unconditional.MovingEndInverse.Uniform

/-! Conjugacy of the actual phase kernel, with the parameter coordinate left untouched. -/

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

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def pulledPhase (G : X ≃L[ℝ] U) (l : X →L[ℝ] ℝ) : U →L[ℝ] ℝ :=
  l.comp G.symm.toContinuousLinearMap

def kernelGauge (G : X ≃L[ℝ] U) (l : X →L[ℝ] ℝ) :
    l.ker ≃L[ℝ] (pulledPhase G l).ker :=
  let f := (G.toContinuousLinearMap.comp l.ker.subtypeL).codRestrict (pulledPhase G l).ker (by
    intro x
    change l (G.symm (G x.val)) = 0
    rw [G.symm_apply_apply]
    exact x.property)
  let g := (G.symm.toContinuousLinearMap.comp
    (pulledPhase G l).ker.subtypeL).codRestrict l.ker (fun x ↦ x.property)
  ContinuousLinearEquiv.equivOfInverse f g (fun x ↦ Subtype.ext (G.symm_apply_apply x.val))
    (fun x ↦ Subtype.ext (G.apply_symm_apply x.val))

theorem gauge_joint (G : X ≃L[ℝ] U) (T : Y ≃L[ℝ] Y) (l : X →L[ℝ] ℝ)
    (D : X →L[ℝ] Y) (D₀ : U →L[ℝ] Y) (P : ℝ →L[ℝ] Y)
    (h : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp D)
    {B C M : ℝ} (hb : ‖G.symm.toContinuousLinearMap‖ ≤ B) (hc : ‖T.toContinuousLinearMap‖ ≤ C)
    (e : ((pulledPhase G l).ker × ℝ) ≃L[ℝ] Y)
    (he : e.toContinuousLinearMap =
      (D₀.coprod (T.toContinuousLinearMap.comp P)).comp (sliceInclusion (pulledPhase G l)))
    (hm : ‖e.symm.toContinuousLinearMap‖ ≤ M) :
    ∃ E : (l.ker × ℝ) ≃L[ℝ] Y,
      E.toContinuousLinearMap = (D.coprod P).comp (sliceInclusion l) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ max B 1 * (M * C) := by
  let F := (kernelGauge G l).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let E := (F.trans e).trans T.symm
  have hn : ‖F.symm.toContinuousLinearMap‖ ≤ max B 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_right _ _)) ?_
    intro x
    change max ‖G.symm x.1.val‖ ‖x.2‖ ≤ _
    have hb' : 0 ≤ max B 1 := zero_le_one.trans (le_max_right _ _)
    refine max_le ?_ ((norm_snd_le x).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)))
    exact (G.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (hb.trans (le_max_left _ _)) (norm_fst_le x) (norm_nonneg _) hb')
  refine ⟨E,?_,?_⟩
  · apply ContinuousLinearMap.ext
    rintro ⟨x,t⟩
    change T.symm (e.toContinuousLinearMap (F (x,t))) = D x.val + P t
    rw [he]
    change T.symm (D₀ (G x.val) + T (P t)) = _
    rw [show D₀ (G x.val) = T (D x.val) from DFunLike.congr_fun h x.val, ← map_add,T.symm_apply_apply]
  · have hm' : 0 ≤ M := (norm_nonneg e.symm.toContinuousLinearMap).trans hm
    change ‖F.symm.toContinuousLinearMap.comp
      (e.symm.toContinuousLinearMap.comp T.toContinuousLinearMap)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hn ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hm hc (norm_nonneg _) hm')) (norm_nonneg _)
      (zero_le_one.trans (le_max_right _ _))

end JainFirst.Unconditional.MovingEndInverse
