module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A local continuous right inverse obtained from one retained right inverse. -/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A X Y : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Correct one original right inverse by inverting its target error. -/
@[expose] def spatialGluingParameterLinearizationRightInverse
    (L : A → X →L[ℝ] Y) (Q : Y →L[ℝ] X) (a : A) : Y →L[ℝ] X :=
  Q.comp ((L a).comp Q).inverse

/-- A norm-continuous operator family and one actual right inverse give
a continuous right inverse on an open neighborhood, agreeing with the
original inverse at the base parameter. -/
theorem exists_spatialGluingParameterLinearizationRightInverse
    (L : A → X →L[ℝ] Y) {U : Set A} (hU : IsOpen U)
    (hL : ContinuousOn L U) {a₀ : A} (ha₀ : a₀ ∈ U)
    (Q : Y →L[ℝ] X) (hQ : (L a₀).comp Q = ContinuousLinearMap.id ℝ Y) :
    ∃ V : Set A, IsOpen V ∧ a₀ ∈ V ∧ V ⊆ U ∧
      ContinuousOn (spatialGluingParameterLinearizationRightInverse L Q) V ∧
      spatialGluingParameterLinearizationRightInverse L Q a₀ = Q ∧
      ∀ a ∈ V, (L a).comp (spatialGluingParameterLinearizationRightInverse L Q a) =
        ContinuousLinearMap.id ℝ Y := by
  let T (a : A) := (L a).comp Q
  have hT : ContinuousOn T U := hL.clm_comp continuousOn_const
  let V := U ∩ T ⁻¹' {L : Y →L[ℝ] Y | L.IsInvertible}
  have hV : IsOpen V := hT.isOpen_inter_preimage hU
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hBase : (T a₀).IsInvertible := by
    change ((L a₀).comp Q).IsInvertible
    rw [hQ]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have hInv : ContinuousOn (fun a ↦ (T a).inverse) V := by
    intro a ha
    exact (((ha.2.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt).comp
      (hT.continuousAt (hU.mem_nhds ha.1))).continuousWithinAt
  refine ⟨V,hV,⟨ha₀,hBase⟩,inter_subset_left,continuousOn_const.clm_comp hInv,?_,?_⟩
  · simp only [spatialGluingParameterLinearizationRightInverse,hQ,
      ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id]
  · intro a ha
    change (L a).comp (Q.comp (T a).inverse) = _
    rw [← ContinuousLinearMap.comp_assoc]
    exact ha.2.self_comp_inverse

end JainFirst.Floer.V4
