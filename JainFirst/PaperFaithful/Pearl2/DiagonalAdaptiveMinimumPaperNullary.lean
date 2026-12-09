module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumCollisionRays
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-! The fixed nullary branch in the paper's exact reflection of the evaluation fibre. -/

public noncomputable section

open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false

/-- This is the whole selected nullary quotient. Its physical backward ray
is also the one for the adapted field by `nullary_output_shared`. -/
def selectedMinimumNullaryEquiv (D : Family) :
    (withMinimumCollisions D).moduli 0 ![] 0 ≃ TriangleNullaryCarrier.Fibre where
  toFun
    | .inl a => a.val
    | .inr (.inl a) => ((by decide : (0 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  invFun a := .inl ⟨a, rfl, rfl⟩
  left_inv
    | .inl _ => rfl
    | .inr (.inl a) => ((by decide : (0 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  right_inv _ := rfl

theorem selectedMinimumNullaryEquiv_class (D : Family) (a : (withMinimumCollisions D).moduli 0 ![] 0) :
    (withMinimumCollisions D).relClass 0 ![] 0 a = trineDiagonalBasis (selectedMinimumNullaryEquiv D a).1 := by
  obtain ⟨b, rfl⟩ := (selectedMinimumNullaryEquiv D).symm.surjective a
  rw [Equiv.apply_symm_apply]
  rfl

theorem selectedNullaryOffMinimum_isEmpty (D : Family) (z : Fin 4) (hz : z ≠ 0) :
    IsEmpty ((withMinimumCollisions D).moduli 0 ![] z) := by
  constructor
  rintro (a | a | a)
  · exact hz a.property.2
  · exact (by decide : (0 : ℕ) ≠ 2) a.property.1
  · exact a.property.1 rfl

theorem selectedNullary_finite (D : Family) (z : Fin 4) : Finite ((withMinimumCollisions D).moduli 0 ![] z) := by
  by_cases hz : z = 0
  · subst z
    exact Finite.of_equiv (Fin 3) ((selectedMinimumNullaryEquiv D).trans fibreEquivIndex).symm
  · let := selectedNullaryOffMinimum_isEmpty D z hz
    infer_instance

theorem selectedNullary_realization (D : Family) :
    Pearl.TriangleNullaryRealization (withMinimumCollisions D) Incidence.axialBasePoint := by
  apply triangleNullaryRealization_of_enumeration _ _ (selectedNullaryOffMinimum_isEmpty D)
    ((selectedMinimumNullaryEquiv D).trans fibreEquivIndex)
  intro a
  rw [selectedMinimumNullaryEquiv_class]
  unfold fibreEquivIndex
  rfl

theorem selectedPaperCurvature (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) :
    TrianglePearlCurvature ((withMinimumCollisions D).counts hf)
      (triangleEvaluationCount triangleProductStructure Incidence.axialBasePoint) :=
  Pearl.triangleCurvature_of_nullaryRealization _ hf _ (selectedNullary_realization D)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
