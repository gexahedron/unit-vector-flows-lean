module

public import JainFirst.Unconditional.MovingEndInverse.Ordinary

/-! Local inverse bounds with the scalar attached only at the retained member. -/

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

/-- The state recovered on a cut from the global slice need only satisfy
the corresponding pulled-back condition. Outside the parameter patch
the local scalar is always zero. -/
def LocalRecovery (D : U →L[ℝ] Y) (P : ℝ →L[ℝ] Y) (ρ : ℝ →L[ℝ] ℝ)
    (phase : X →L[ℝ] ℝ) (put : U →L[ℝ] X) (cut : X →L[ℝ] U) (B : ℝ) : Prop :=
  ∃ S : Y →L[ℝ] U × ℝ, ‖S‖ ≤ B ∧
    (D.coprod P).comp S = ContinuousLinearMap.id ℝ Y ∧
    (∀ y, phase (put (S y).1) = 0) ∧
    ∀ x t, phase x = 0 → S (D (cut x) + P (ρ t)) = (cut x,ρ t)

theorem local_state (D : U →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (put : U →L[ℝ] X) (cut : X →L[ℝ] U) {B : ℝ}
    (S : Y →L[ℝ] U) (hr : D.comp S = ContinuousLinearMap.id ℝ Y)
    (hz : ∀ y, phase (put (S y)) = 0)
    (hl : ∀ x, phase x = 0 → S (D (cut x)) = cut x) (hb : ‖S‖ ≤ B) :
    LocalRecovery D 0 0 phase put cut B := by
  refine ⟨S.prod 0,?_,?_,hz,?_⟩
  · refine le_trans ?_ hb
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    intro y
    change max ‖S y‖ ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero,max_eq_left (norm_nonneg _)]
    exact S.le_opNorm y
  · apply ContinuousLinearMap.ext
    intro y
    change D (S y) + 0 = y
    rw [add_zero]
    exact DFunLike.congr_fun hr y
  · intro x t hx
    change (S (D (cut x) + 0), (0 : ℝ)) = (cut x,0)
    rw [add_zero, hl x hx]

theorem local_stationary (D : U →L[ℝ] Y) (e : U ≃L[ℝ] Y)
    (he : e.toContinuousLinearMap = D)
    (phase : X →L[ℝ] ℝ) (put : U →L[ℝ] X) (cut : X →L[ℝ] U)
    (hz : ∀ u, phase (put u) = 0) {B : ℝ} (hb : ‖e.symm.toContinuousLinearMap‖ ≤ B) :
    LocalRecovery D 0 0 phase put cut B := by
  subst D
  exact local_state _ _ _ _ e.symm.toContinuousLinearMap
    (ContinuousLinearMap.ext fun y ↦ e.apply_symm_apply y)
    (fun _ ↦ hz _) (fun _ _ ↦ e.symm_apply_apply _) hb

theorem local_member (D : U →L[ℝ] Y) (P : ℝ →L[ℝ] Y) (ρ : ℝ →L[ℝ] ℝ)
    (e : (U × ℝ) ≃L[ℝ] Y) (he : e.toContinuousLinearMap = D.coprod P)
    (phase : X →L[ℝ] ℝ) (put : U →L[ℝ] X) (cut : X →L[ℝ] U)
    (hz : ∀ u, phase (put u) = 0) {B : ℝ} (hb : ‖e.symm.toContinuousLinearMap‖ ≤ B) :
    LocalRecovery D P ρ phase put cut B := by
  refine ⟨e.symm.toContinuousLinearMap,hb,?_,fun _ ↦ hz _,?_⟩
  · rw [← he]
    exact ContinuousLinearMap.ext fun y ↦ e.apply_symm_apply y
  · intro x t _
    change e.symm ((D.coprod P) (cut x,ρ t)) = _
    rw [← he]
    exact e.symm_apply_apply _


end JainFirst.Unconditional.MovingEndInverse
