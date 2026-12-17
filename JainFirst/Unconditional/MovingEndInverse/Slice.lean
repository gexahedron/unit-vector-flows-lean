module

public import JainFirst.StripGluingInverse

/-! A splice preserving the original physical phase gives an isomorphism on the state slice times the parameter. -/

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

/-- Only the state is cut by the physical test. -/
def sliceInclusion (phase : X →L[ℝ] ℝ) : (phase.ker × ℝ) →L[ℝ] X × ℝ :=
  phase.ker.subtypeL.prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- The corrected inverse retains the original norm on the slice and the
real parameter. The estimate applies directly to the restricted derivative. -/
theorem inverse_on_physical_slice [CompleteSpace Y]
    (phase : X →L[ℝ] ℝ) (D : X × ℝ →L[ℝ] Y) (Q : Y →L[ℝ] X × ℝ)
    (hphase : ∀ y, phase (Q y).1 = 0)
    (hR : ‖D.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2)
    (hL : ∀ x : X × ℝ, phase x.1 = 0 → ‖Q (D x) - x‖ ≤ 1 / 2 * ‖x‖) :
    ∃ e : (phase.ker × ℝ) ≃L[ℝ] Y,
      e.toContinuousLinearMap = D.comp (sliceInclusion phase) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ‖Q‖ := by
  let L := D.comp (sliceInclusion phase)
  let A := (ContinuousLinearMap.fst ℝ X ℝ).comp Q
  let B := (ContinuousLinearMap.snd ℝ X ℝ).comp Q
  let S := (A.codRestrict phase.ker (fun y ↦ hphase y)).prod B
  have he (y : Y) : sliceInclusion phase (S y) = Q y := rfl
  have hS : ‖S‖ ≤ ‖Q‖ :=
    S.opNorm_le_bound (norm_nonneg Q) fun y ↦ Q.le_opNorm y
  have hcomp : L.comp S = D.comp Q := by
    ext1 y
    exact congrArg D (he y)
  obtain ⟨U,hU,hBound⟩ :=
    JainFirst.StripGluing.exists_rightInverse_of_approx_half L S (by rwa [hcomp])
  have hi : Injective L := by
    intro x y heq
    have hz : L (x-y) = 0 := by rw [map_sub,heq,sub_self]
    have h := hL (sliceInclusion phase (x-y)) (x-y).1.property
    change ‖Q (L (x-y)) - sliceInclusion phase (x-y)‖ ≤ 1 / 2 * ‖sliceInclusion phase (x-y)‖ at h
    rw [hz,map_zero,zero_sub,norm_neg] at h
    change ‖x-y‖ ≤ 1 / 2 * ‖x-y‖ at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have hr (y : Y) : L (U y) = y := DFunLike.congr_fun hU y
  let e := ContinuousLinearEquiv.equivOfInverse L U (fun x ↦ hi (hr (L x))) hr
  exact ⟨e,rfl,hBound.trans (mul_le_mul_of_nonneg_left hS (by norm_num))⟩

end JainFirst.Unconditional.MovingEndInverse
