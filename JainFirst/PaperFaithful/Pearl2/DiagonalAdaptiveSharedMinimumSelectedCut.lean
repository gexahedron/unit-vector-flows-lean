module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNeck
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The minimum ordered length-zero seam and infinite neck use the same
physical marked leaf and stationary rays as the actual selected curvature cut. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

private abbrev minimumCutInputs (upper : Bool) : Fin (block upper).outerArity → Fin 4 :=
  (block upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 0

private theorem minimumCutInputs_eq (upper : Bool) :
    (fun j ↦ minimumCutInputs upper (Fin.cast (block_outer_arity upper).symm j)) = ![0, 0] := by
  funext j
  calc
    _ = 0 := block_outer_zero upper _
    _ = _ := by fin_cases j <;> rfl

private def sharedMinimumCutBinary (upper : Bool) :
    SharedRigidBinary (block upper).outerArity (minimumCutInputs upper) 0 :=
  ⟨block_outer_arity upper, by simp only [minimumCutInputs, block_outer_zero, Fin.val_zero, Finset.sum_const_zero],
    (minimumCutInputs_eq upper).symm ▸ sharedMinimumY⟩

private theorem sharedMinimumCutBinary_unique (D : Family) (upper : Bool) :
    Subsingleton ((withSharedRigidBinary D).moduli (block upper).outerArity (minimumCutInputs upper) 0) := by
  let transfer {n : ℕ} (h : n = 2) (x : Fin n → Fin 4) :
      (withSharedRigidBinary D).moduli n x 0 ≃
        (withSharedRigidBinary D).moduli 2 (fun j ↦ x (Fin.cast h.symm j)) 0 := by
    subst n
    exact Equiv.refl _
  let e := (transfer (block_outer_arity upper) (minimumCutInputs upper)).trans
    ((Equiv.cast (congrArg (fun x : Fin 2 → Fin 4 ↦ (withSharedRigidBinary D).moduli 2 x 0)
      (minimumCutInputs_eq upper))).trans (sharedRigidBinary_cupSlotEquiv D 0 0 0 rfl))
  exact ⟨fun a b ↦ e.injective ((sharedMinimumY_unique (e a)).trans (sharedMinimumY_unique (e b)).symm)⟩

def sharedMinimumSelectedCut (D : Family) (i : Fin 3) (upper : Bool) :
    (withSharedRigidBinary D).Broken ![0] 0 :=
  ⟨block upper, 0,
    .inr ⟨.inl ⟨⟨i, Quotient.mk _ (normalizedRaw i)⟩, rfl, rfl⟩,
      Or.inl (by change (0 : ℕ) ≠ 2; decide)⟩,
    .inl (sharedMinimumCutBinary upper)⟩

theorem sharedMinimumSelectedCut_class (D : Family) (i : Fin 3) (upper : Bool) :
    (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumSelectedCut D i upper) =
      (target i upper).tree.relClass := by
  rw [target_relClass]
  change trineDiagonalBasis i + 0 = trineDiagonalBasis i
  exact add_zero _

/-- At either end of the neck length range the physical one-marked
leaf is already the selected normalized nullary map. -/
theorem sharedMinimumNeckLeaf_eq (i : Fin 3) (upper : Bool) (L : Ici (0 : ℝ))
    (u : SharedMinimumNeckFibre upper i L) :
    u.leaf = Quotient.mk _ (normalizedRaw i).disc := by
  rw [u.leaf_eq, trineShearMorsePoint_zero]
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
