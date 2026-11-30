module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinarySelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamUnary
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamUnary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The geometric inserted cut uses the literal common counted binary and nullary pieces. -/

public noncomputable section

open TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev sharedCutBlock (upper : Bool) : AInfinityBlock 1 := topCurvatureBlock (!upper)

private abbrev sharedCutInputs (upper : Bool) : Fin (sharedCutBlock upper).outerArity → Fin 4 :=
  (sharedCutBlock upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] 0

private theorem cut_arity (upper : Bool) : (sharedCutBlock upper).outerArity = 2 :=
  block_outer_arity (!upper)

private theorem cut_inputs (upper : Bool) :
    (fun j ↦ sharedCutInputs upper (Fin.cast (cut_arity upper).symm j)) =
      sharedTopBinaryInputs (sharedTopExteriorFlag upper) := by
  have h : sharedCutInputs upper = (sharedCutBlock upper).replaceInputs ![3] 0 :=
    (sharedCutBlock upper).map_replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ())
      (fun _ _ z ↦ z) ![3] (0 : Fin 4)
  rw [h]
  funext j
  cases upper <;> fin_cases j <;> rfl

private theorem cut_index (upper : Bool) : (∑ j, (sharedCutInputs upper j).val) = (3 : Fin 4).val := by
  let e := finCongr (cut_arity upper)
  calc
    (∑ j, (sharedCutInputs upper j).val) =
        ∑ j : Fin 2, (sharedCutInputs upper (Fin.cast (cut_arity upper).symm j)).val := by
      apply Fintype.sum_equiv e
      intro j
      exact congrArg (fun a ↦ (sharedCutInputs upper a).val) (e.symm_apply_apply j).symm
    _ = ∑ j : Fin 2, (sharedTopBinaryInputs (sharedTopExteriorFlag upper) j).val := by
      exact Finset.sum_congr rfl (fun j _ ↦ congrArg Fin.val (congrFun (cut_inputs upper) j))
    _ = (3 : Fin 4).val := by
      rw [Fin.sum_univ_two]
      cases upper <;> decide

private def sharedTopCutBinary (upper : Bool) :
    SharedRigidBinary (sharedCutBlock upper).outerArity (sharedCutInputs upper) 3 :=
  ⟨cut_arity upper, cut_index upper, (cut_inputs upper).symm ▸ sharedTopBinaryY (sharedTopExteriorFlag upper)⟩

/-- The actual common selected curvature insertion retains the original
minimum nullary output and the generator-independent cut at its distinct root. -/
def sharedTopSelectedCut (D : Family) (i : Fin 3) (upper : Bool) :
    (withSharedRigidBinary D).Broken ![3] 3 :=
  ⟨sharedCutBlock upper, 0,
    .inr ⟨.inl ⟨⟨i, Quotient.mk _ (normalizedRaw i)⟩, rfl, rfl⟩,
      Or.inl (by change (0 : ℕ) ≠ 2; decide)⟩,
    .inl (sharedTopCutBinary upper)⟩

theorem sharedTopSelectedCut_class (D : Family) (i : Fin 3) (upper : Bool) :
    (withSharedRigidBinary D).brokenClass ![3] 3 (sharedTopSelectedCut D i upper) =
      trineDiagonalBasis i := by
  change trineDiagonalBasis i + 0 = trineDiagonalBasis i
  exact add_zero _

theorem sharedTopSelectedCut_class_matches_seam (D : Family) (i : Fin 3) (upper : Bool) :
    (withSharedRigidBinary D).brokenClass ![3] 3 (sharedTopSelectedCut D i upper) =
      (sharedSeamDisc (SharedSeamHead upper) i upper).tree.relClass := by
  rw [sharedTopSelectedCut_class, sharedSeamDisc_class]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
