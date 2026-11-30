module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopAttachedCompact
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSelectedCut
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSelectedCut
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamUnary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopAttachedCompact
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumActualBoundary

/-! The finite Morse cuts and both actual infinite-neck cuts exhaust the
broken configurations of the literal common selected top slot. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

private def sharedUnaryLift (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4) :
    (withMinimumCollisions D).moduli 1 x z ≃ (withSharedRigidBinary D).moduli 1 x z :=
  sharedRigidBinary_otherArity D 1 x z (by decide)

private def sharedFiniteTopBroken (D : Family) :
    TopWholeUnaryBroken D ≃
      {u : (withSharedRigidBinary D).Broken ![3] 3 // u.1 = topUnaryBlock} :=
  (unaryUnpack (withMinimumCollisions D)).trans
    ((Equiv.sigmaCongrRight fun y ↦ Equiv.prodCongr
      (sharedUnaryLift D (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) y)
      (sharedUnaryLift D (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y) 3)).trans
        (unaryUnpack (withSharedRigidBinary D)).symm)

private theorem sharedFiniteTopBroken_class (D : Family) (u : TopWholeUnaryBroken D) :
    (withSharedRigidBinary D).brokenClass ![3] 3 (sharedFiniteTopBroken D u).val =
      (withMinimumCollisions D).brokenClass ![3] 3 u.val := by
  obtain ⟨⟨b, y, u, v⟩, hb⟩ := u
  change b = topUnaryBlock at hb
  subst b
  let x := topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]
  let z := topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y
  change (withSharedRigidBinary D).relClass 1 x y (sharedUnaryLift D x y u) +
    (withSharedRigidBinary D).relClass 1 z 3 (sharedUnaryLift D z 3 v) = _
  unfold sharedUnaryLift
  rw [sharedRigidBinary_otherArity_class, sharedRigidBinary_otherArity_class]
  rfl

private theorem sharedTopCurvature_unique (D : Family) (upper : Bool) :
    Subsingleton ((withSharedRigidBinary D).moduli (sharedCutBlock upper).outerArity (sharedCutInputs upper) 3) := by
  let transfer {n : ℕ} (h : n = 2) (x : Fin n → Fin 4) :
      (withSharedRigidBinary D).moduli n x 3 ≃
        (withSharedRigidBinary D).moduli 2 (fun j ↦ x (Fin.cast h.symm j)) 3 := by
    subst n
    exact Equiv.refl _
  let e := (transfer (cut_arity upper) (sharedCutInputs upper)).trans
    (Equiv.cast (congrArg (fun x : Fin 2 → Fin 4 ↦ (withSharedRigidBinary D).moduli 2 x 3) (cut_inputs upper)))
  cases upper
  · have h : sharedTopBinaryInputs (sharedTopExteriorFlag false) = ![3, 0] := by
      funext j
      fin_cases j <;> rfl
    let f := e.trans ((Equiv.cast
      (congrArg (fun x : Fin 2 → Fin 4 ↦ (withSharedRigidBinary D).moduli 2 x 3) h)).trans
        (sharedRigidBinary_cupSlotEquiv D 3 0 3 (by decide)))
    exact ⟨fun a b ↦ f.injective ((sharedBinaryCupY_unique 3 0 3 (by decide) (f a)).trans
      (sharedBinaryCupY_unique 3 0 3 (by decide) (f b)).symm)⟩
  · have h : sharedTopBinaryInputs (sharedTopExteriorFlag true) = ![0, 3] := by
      funext j
      fin_cases j <;> rfl
    let f := e.trans ((Equiv.cast
      (congrArg (fun x : Fin 2 → Fin 4 ↦ (withSharedRigidBinary D).moduli 2 x 3) h)).trans
        (sharedRigidBinary_cupSlotEquiv D 0 3 3 (by decide)))
    exact ⟨fun a b ↦ f.injective ((sharedBinaryCupY_unique 0 3 3 (by decide) (f a)).trans
      (sharedBinaryCupY_unique 0 3 3 (by decide) (f b)).symm)⟩

private abbrev SharedTopCurvatureBroken (D : Family) :=
  {u : (withSharedRigidBinary D).Broken ![3] 3 // u.1.length = 0}

private def sharedTopCurvatureEquiv (D : Family) : Fin 3 × Bool ≃ SharedTopCurvatureBroken D := by
  let pack : Fin 3 × Bool → SharedTopCurvatureBroken D :=
    fun a ↦ ⟨sharedTopSelectedCut D a.1 a.2, rfl⟩
  refine Equiv.ofBijective pack ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h := congrArg Subtype.val he
    have hi := congrArg ((withSharedRigidBinary D).brokenClass ![3] 3) h
    change (withSharedRigidBinary D).brokenClass ![3] 3 (sharedTopSelectedCut D i a) =
      (withSharedRigidBinary D).brokenClass ![3] 3 (sharedTopSelectedCut D j b) at hi
    rw [sharedTopSelectedCut_class, sharedTopSelectedCut_class] at hi
    have hb := congrArg (fun u : (withSharedRigidBinary D).Broken ![3] 3 ↦ u.1.start) h
    change (nodeSlot (!a)).val = (nodeSlot (!b)).val at hb
    have hab : a = b := by cases a <;> cases b <;> simp_all [nodeSlot]
    exact Prod.ext (trineDiagonalBasis.injective hi) hab
  · rintro ⟨⟨⟨l, j⟩, y, u, v⟩, h⟩
    have hl : l = (0 : Fin 2) := Fin.ext h
    subst l
    obtain ⟨upper, hj⟩ : ∃ upper : Bool, j = nodeSlot (!upper) := by
      change Fin 2 at j
      fin_cases j
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    subst j
    rcases u with bad | ⟨u, hu⟩
    · exact ((by decide : (0 : ℕ) ≠ 2) bad.arity).elim
    rcases u with a | (bad | bad)
    · obtain ⟨⟨i, a⟩, ha⟩ := a
      have hy : y = 0 := ha.2
      subst y
      let := sharedTopCurvature_unique D upper
      have hv : v = Sum.inl (sharedTopCutBinary upper) := Subsingleton.elim _ _
      let : Subsingleton (ClassFibre (trineDiagonalBasis i)) :=
        ((Nat.card_eq_one_iff_unique).1 (by rw [← topCollisionNullaryClass_card_eq_selected,
          topCollisionNullaryClass_diagonal_card])).1
      have hd : a = Quotient.mk _ (normalizedRaw i) := Subsingleton.elim _ _
      subst v
      subst a
      exact ⟨(i, upper), rfl⟩
    · exact ((by decide : (0 : ℕ) ≠ 2) bad.property.1).elim
    · exact (bad.property.1 rfl).elim

private def topCurvatureComplement (D : Family) : SharedTopCurvatureBroken D ≃
    {u : (withSharedRigidBinary D).Broken ![3] 3 // u.1 ≠ topUnaryBlock} :=
  (Equiv.refl _).subtypeEquiv fun u ↦ (block_ne_unary_iff_zero u.1).symm

/-- Both finite and infinite chart ends are the complete broken carrier
of the same selected unary and binary data. -/
def sharedTopAttachedEndsEquivBroken (D : Family) :
    SharedTopAttachedEnds D ≃ (withSharedRigidBinary D).Broken ![3] 3 :=
  (Equiv.sigmaSumDistrib (TopFiniteEnd D) (fun _ ↦ Bool)).trans
    ((Equiv.sumCongr
      ((Equiv.sigmaEquivProdOfEquiv fun i ↦ (finiteEndEquiv D i).symm).trans
        ((topWholeUnaryBrokenEquiv D).trans (sharedFiniteTopBroken D)))
      ((Equiv.sigmaEquivProd _ _).trans ((sharedTopCurvatureEquiv D).trans (topCurvatureComplement D)))).trans
      (Equiv.Set.sumCompl {u : (withSharedRigidBinary D).Broken ![3] 3 | u.1 = topUnaryBlock}))

theorem sharedTopAttachedEndsEquivBroken_class (D : Family) (a : SharedTopAttachedEnds D) :
    (withSharedRigidBinary D).brokenClass ![3] 3 (sharedTopAttachedEndsEquivBroken D a) =
      sharedTopAttachedEndClass D a := by
  obtain ⟨i, u | upper⟩ := a
  · change (withSharedRigidBinary D).brokenClass ![3] 3
      (sharedFiniteTopBroken D (topWholeUnaryBrokenEquiv D (i, (finiteEndEquiv D i).symm u))).val = _
    rw [sharedFiniteTopBroken_class, topWholeUnaryBrokenEquiv_class]
    rfl
  · exact sharedTopSelectedCut_class D i upper

/-- The complete top Maslov-two selected compactification has the
actual two-unary and ordered curvature breaks on the common family. -/
theorem sharedTopAttached_actualBoundary (D : Family) :
    PSS.BoundaryCompactification SharedTopAttachedClassInterior
      ((withSharedRigidBinary D).brokenClass ![3] 3) := by
  refine compactification_transport (fun _ ↦ Homeomorph.refl _) (sharedTopAttachedEndsEquivBroken D).symm
    (fun a ↦ ?_) (sharedTopAttachedCompactification D)
  rw [← sharedTopAttachedEndsEquivBroken_class, Equiv.apply_symm_apply]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
