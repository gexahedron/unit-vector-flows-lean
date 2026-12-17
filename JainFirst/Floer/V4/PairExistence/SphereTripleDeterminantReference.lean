module

public import JainFirst.Floer.V4.PairExistence.SphereProductComplexRegrouping
public import JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
public import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# A fixed comparison of the two tangent determinant conventions

The common sphere-product core uses the standard real coordinate plane. The
existing trine determinant line uses a different fixed real reference plane.
A fixed complex equivalence carrying one reference to the other reconciles
these coordinate conventions before transporting the actual tangent sections.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped Manifold unitInterval

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The fixed complex linear regrouping of three model coordinates. -/
def tripleModelRegrouping : (Fin 3 → ℂ) ≃L[ℂ] TrineComplexCoordinates :=
  (show (Fin 3 → ℂ) ≃ₗ[ℂ] TrineComplexCoordinates from
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun x ↦ ![x.1, x.2.1, x.2.2]
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearEquiv

private def regroupedReference : Submodule ℝ TrineComplexCoordinates :=
  (sphereProductComplexRealReference (Fin 3)).map
    (tripleModelRegrouping.toLinearMap.restrictScalars ℝ)

private theorem regroupedReference_isComplexRealForm : IsComplexRealForm regroupedReference := by
  apply ((tripleModelRegrouping.toLinearEquiv.restrictScalars ℝ).isMaximalTotallyReal_map_iff ?_).2
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
  apply LinearMap.ext
  intro x
  exact (tripleModelRegrouping.map_smul Complex.I x).symm

private def trineReferenceCorrection : TrineComplexCoordinates ≃ₗ[ℂ] TrineComplexCoordinates :=
  (regroupedReference_isComplexRealForm.exists_linearEquiv_map_eq trineDeterminantReference).choose

/-- One fixed complex model equivalence matches the actual reference-plane
conventions in the two presentations. It is independent of every strip. -/
def trineReferenceRegrouping : (Fin 3 → ℂ) ≃L[ℂ] TrineComplexCoordinates :=
  tripleModelRegrouping.trans trineReferenceCorrection.toContinuousLinearEquiv

/-- The reference planes are matched exactly, including their squared
orientation-free determinant convention. -/
theorem trineReferenceRegrouping_map_reference :
    (sphereProductComplexRealReference (Fin 3)).map
      (trineReferenceRegrouping.toLinearMap.restrictScalars ℝ) = trineDiscMaslovLoop 0 := by
  change (sphereProductComplexRealReference (Fin 3)).map
    ((trineReferenceCorrection.toLinearMap.restrictScalars ℝ).comp
      (tripleModelRegrouping.toLinearMap.restrictScalars ℝ)) = _
  rw [Submodule.map_comp]
  exact (regroupedReference_isComplexRealForm.exists_linearEquiv_map_eq
    trineDeterminantReference).choose_spec

end JainFirst.Floer.V4
