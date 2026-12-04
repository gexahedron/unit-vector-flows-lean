module

public import JainFirst.Floer.GraphDiscRegroupTube
public import JainFirst.GraphBranes

/-! Literal grouping of the two darts of each original graph edge. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 130000

variable {E : Type} [Fintype E]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Iₑ" => ModelWithCorners.pi
  (fun _ : E ↦ ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)

/-- Pair the original false and true darts of each edge. -/
def graphStageRegroupEquiv (A : Type) : (Dart E → A) ≃ (E → A × A) where
  toFun x e := (x (e, false), x (e, true))
  invFun x d := if d.2 then (x d.1).2 else (x d.1).1
  left_inv x := by funext ⟨e, b⟩; cases b <;> rfl
  right_inv _ := rfl

/-- The raw real dart model and the product of true edge models have the
same sup norm under the literal pairing. -/
def graphStageRegroupLinear : (Dart E → F) ≃ₗᵢ[ℝ] (E → F × F) where
  toEquiv := graphStageRegroupEquiv F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      intro e
      exact max_le (norm_le_pi_norm x (e, false)) (norm_le_pi_norm x (e, true))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      rintro ⟨e, b⟩
      have h := norm_le_pi_norm (graphStageRegroupEquiv F x) e
      cases b
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h

/-- The actual original dart manifold, regrouped into its edge factors. -/
def graphStageRegroupDiffeomorph :
    (Dart E → UnitSphere) ≃ₘ⟮Iₛ, Iₑ⟯ (E → UnitSphere × UnitSphere) where
  toEquiv := graphStageRegroupEquiv UnitSphere
  contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply.prodMk contMDiff_apply
  contMDiff_invFun := by
    apply contMDiff_pi_iff.2
    rintro ⟨e, b⟩
    cases b
    · exact contMDiff_fst.comp contMDiff_apply
    · exact contMDiff_snd.comp contMDiff_apply

/-- The physical regrouping derivative is the identical raw-slot map. -/
theorem graphStageRegroup_mfderiv (x : Dart E → UnitSphere) :
    mfderiv Iₛ Iₑ graphStageRegroupDiffeomorph x =
      (graphStageRegroupLinear (E := E)).toContinuousLinearEquiv.toContinuousLinearMap := by
  let A (e : E) : (Dart E → F) →L[ℝ] F × F :=
    (ContinuousLinearMap.proj (e, false)).prod (ContinuousLinearMap.proj (e, true))
  have h : HasMFDerivAt Iₛ Iₑ graphStageRegroupDiffeomorph x (ContinuousLinearMap.pi A) := by
    apply TauCeti.hasMFDerivAt_pi
    intro e
    exact (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (e, false) x).prodMk
      (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (e, true) x)
  exact h.mfderiv.trans (by ext u e <;> rfl)

end JainFirst.NativeInterface.V2
