module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The entire broken carrier of the selected top slot, including both curvature placements. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private def unaryUnpack (C : Family) :
    {u : C.Broken ![3] 3 // u.1 = topUnaryBlock} ≃
      Σ y : Fin 4,
        C.moduli 1 (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) y ×
          C.moduli 1 (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y) 3 where
  toFun := by
    rintro ⟨⟨b, y, u, v⟩, hb⟩
    change b = topUnaryBlock at hb
    subst b
    exact ⟨y, u, v⟩
  invFun a := ⟨⟨topUnaryBlock, a.1, a.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨b, y, u, v⟩, hb⟩
    change b = topUnaryBlock at hb
    subst b
    rfl
  right_inv _ := rfl

private def sameUnary (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4) :
    (withTopCollisionPieces D).moduli 1 x z ≃ (withMinimumCollisions D).moduli 1 x z :=
  (topPiecesOtherEquiv D 1 x z (fun h ↦ (by decide : (1 : ℕ) ≠ 2) h.2.choose)).symm.trans
    (withTopCollisionNullaryEquiv D 1 x z)

private theorem sameUnary_class (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4)
    (u : (withTopCollisionPieces D).moduli 1 x z) :
    (withMinimumCollisions D).relClass 1 x z (sameUnary D x z u) =
      (withTopCollisionPieces D).relClass 1 x z u := by
  let e := topPiecesOtherEquiv D 1 x z (fun h ↦ (by decide : (1 : ℕ) ≠ 2) h.2.choose)
  have h := topPiecesOtherEquiv_class D 1 x z
    (fun h ↦ (by decide : (1 : ℕ) ≠ 2) h.2.choose) (e.symm u)
  change (withTopCollisionPieces D).relClass 1 x z (e (e.symm u)) =
    (withTopCollisionNullary D).relClass 1 x z (e.symm u) at h
  rw [Equiv.apply_symm_apply] at h
  exact (withTopCollisionNullaryEquiv_class D 1 x z (e.symm u)).trans h.symm

/-- Both unary pieces are the same actual physical configurations under the new selector. -/
def topUnaryBrokenComparison (D : Family) :
    {u : (withTopCollisionPieces D).Broken ![3] 3 // u.1 = topUnaryBlock} ≃ TopWholeUnaryBroken D :=
  (unaryUnpack (withTopCollisionPieces D)).trans
    ((Equiv.sigmaCongrRight fun y ↦
      Equiv.prodCongr
        (sameUnary D (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) y)
        (sameUnary D (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y) 3)).trans
      (unaryUnpack (withMinimumCollisions D)).symm)

theorem topUnaryBrokenComparison_class (D : Family)
    (u : {u : (withTopCollisionPieces D).Broken ![3] 3 // u.1 = topUnaryBlock}) :
    (withMinimumCollisions D).brokenClass ![3] 3 (topUnaryBrokenComparison D u).val =
      (withTopCollisionPieces D).brokenClass ![3] 3 u.val := by
  obtain ⟨⟨b, y, u, v⟩, hb⟩ := u
  change b = topUnaryBlock at hb
  subst b
  let x := topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]
  let z := topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y
  change (withMinimumCollisions D).relClass 1 x y (sameUnary D x y u) +
      (withMinimumCollisions D).relClass 1 z 3 (sameUnary D z 3 v) =
    (withTopCollisionPieces D).relClass 1 x y u + (withTopCollisionPieces D).relClass 1 z 3 v
  rw [sameUnary_class, sameUnary_class]

private theorem block_ne_unary_iff_zero (b : AInfinityBlock 1) :
    b ≠ topUnaryBlock ↔ b.length = 0 := by
  refine ⟨fun h ↦ ?_, fun h hz ↦ ?_⟩
  · by_contra hn
    obtain ⟨k, j⟩ := b
    have hk : k = (1 : Fin 2) := by
      apply Fin.ext
      change k.val ≠ 0 at hn
      change k.val = 1
      have hk : k.val < 2 := k.isLt
      omega
    subst k
    have hj : j = 0 := by
      apply Fin.ext
      change j.val = 0
      have hj : j.val < 1 := j.isLt
      omega
    subst j
    exact h rfl
  · subst b
    exact (by decide : (1 : ℕ) ≠ 0) h

private def topCurvatureComplement (D : Family) : TopCurvatureBroken D ≃
    {u : (withTopCollisionPieces D).Broken ![3] 3 // u.1 ≠ topUnaryBlock} :=
  (Equiv.refl _).subtypeEquiv fun u ↦ (block_ne_unary_iff_zero u.1).symm

/-- The complete physical top broken carrier consists of the two
enumerated kinds of actual two-stage configurations. -/
def topActualWholeBrokenEquiv (D : Family) :
    (Fin 3 × TopMorseTail) ⊕ (Fin 3 × Bool) ≃ (withTopCollisionPieces D).Broken ![3] 3 :=
  (Equiv.sumCongr
    ((topWholeUnaryBrokenEquiv D).trans (topUnaryBrokenComparison D).symm)
    ((topCurvatureBrokenEquiv D).trans (topCurvatureComplement D))).trans
    (Equiv.Set.sumCompl {u : (withTopCollisionPieces D).Broken ![3] 3 | u.1 = topUnaryBlock})

theorem topActualWholeBrokenEquiv_class (D : Family)
    (u : (Fin 3 × TopMorseTail) ⊕ (Fin 3 × Bool)) :
    (withTopCollisionPieces D).brokenClass ![3] 3 (topActualWholeBrokenEquiv D u) =
      Sum.elim (fun a : Fin 3 × TopMorseTail ↦ trineDiagonalBasis a.1)
        (fun a : Fin 3 × Bool ↦ trineDiagonalBasis a.1) u := by
  rcases u with a | a
  · let e := topUnaryBrokenComparison D
    change (withTopCollisionPieces D).brokenClass ![3] 3 (e.symm (topWholeUnaryBrokenEquiv D a)).val =
      trineDiagonalBasis a.1
    rw [← topUnaryBrokenComparison_class, Equiv.apply_symm_apply, topWholeUnaryBrokenEquiv_class]
  · exact topCurvatureBrokenEquiv_class D a

/-- All physical observations of the top boundary, with their diagonal labels. -/
abbrev TopSelectedPhysicalEnds (D : Family) := Σ i : Fin 3, TopPhysicalEnd D i

def topSelectedPhysicalEndClass (D : Family) (u : TopSelectedPhysicalEnds D) :
    IntegralTrineRelativeSecondHomology := trineDiagonalBasis u.1

def topSelectedPhysicalEndEquivBroken (D : Family) :
    TopSelectedPhysicalEnds D ≃ (withTopCollisionPieces D).Broken ![3] 3 :=
  (Equiv.sigmaSumDistrib (TopFiniteEnd D) (fun i ↦ range (topCollisionTarget i))).trans
    ((Equiv.sumCongr
      (Equiv.sigmaEquivProdOfEquiv (fun i ↦ (finiteEndEquiv D i).symm))
      (Equiv.sigmaEquivProdOfEquiv (fun i ↦ (Equiv.ofInjective _ (topCollisionTarget_injective i)).symm))).trans
      (topActualWholeBrokenEquiv D))

/-- The literal finite breaks and both literal collision targets
have the same integral labels as the corresponding selected pieces. -/
theorem topSelectedClassPreservingGluing (D : Family) :
    PSS.ClassPreservingGluing (topSelectedPhysicalEndClass D)
      ((withTopCollisionPieces D).brokenClass ![3] 3) := by
  refine ⟨topSelectedPhysicalEndEquivBroken D, ?_⟩
  rintro ⟨i, a | a⟩
  · change trineDiagonalBasis i = (withTopCollisionPieces D).brokenClass ![3] 3
      (topActualWholeBrokenEquiv D (.inl (i, (finiteEndEquiv D i).symm a)))
    exact (topActualWholeBrokenEquiv_class D (.inl (i, (finiteEndEquiv D i).symm a))).symm
  · change trineDiagonalBasis i = (withTopCollisionPieces D).brokenClass ![3] 3
      (topActualWholeBrokenEquiv D (.inr (i, (Equiv.ofInjective _ (topCollisionTarget_injective i)).symm a)))
    exact (topActualWholeBrokenEquiv_class D
      (.inr (i, (Equiv.ofInjective _ (topCollisionTarget_injective i)).symm a))).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
