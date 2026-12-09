module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumAttachedCompact
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumSelectedCut
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumSelectedCut
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumExhaustion
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBrokenExhaustion
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation

/-! The antipodal Morse cuts and both ordered curvature cuts exhaust the
minimum broken configurations of the shared selector. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private def minimumUnaryUnpack (C : Family) :
    {u : C.Broken ![0] 0 // u.1 = wholeUnary} ≃
      Σ y : Fin 4,
        C.moduli 1 (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y ×
          C.moduli 1 (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0 where
  toFun := by
    rintro ⟨⟨b, y, u, v⟩, hb⟩
    change b = wholeUnary at hb
    subst b
    exact ⟨y, u, v⟩
  invFun a := ⟨⟨wholeUnary, a.1, a.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨b, y, u, v⟩, hb⟩
    change b = wholeUnary at hb
    subst b
    rfl
  right_inv _ := rfl

private def sharedMinimumUnaryBroken (D : Family) :
    {u : (withMinimumCollisions D).Broken ![0] 0 // u.1 = wholeUnary} ≃
      {u : (withSharedRigidBinary D).Broken ![0] 0 // u.1 = wholeUnary} :=
  (minimumUnaryUnpack (withMinimumCollisions D)).trans
    ((Equiv.sigmaCongrRight fun y ↦ Equiv.prodCongr
      (sharedRigidBinary_otherArity D 1 _ y (by decide))
      (sharedRigidBinary_otherArity D 1 _ 0 (by decide))).trans
        (minimumUnaryUnpack (withSharedRigidBinary D)).symm)

private theorem sharedMinimumUnaryBroken_class (D : Family)
    (u : {u : (withMinimumCollisions D).Broken ![0] 0 // u.1 = wholeUnary}) :
    (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumUnaryBroken D u).val =
      (withMinimumCollisions D).brokenClass ![0] 0 u.val := by
  obtain ⟨⟨b, y, u, v⟩, hb⟩ := u
  change b = wholeUnary at hb
  subst b
  let x := wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]
  let z := wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y
  change (withSharedRigidBinary D).relClass 1 x y (sharedRigidBinary_otherArity D 1 x y (by decide) u) +
    (withSharedRigidBinary D).relClass 1 z 0 (sharedRigidBinary_otherArity D 1 z 0 (by decide) v) =
    (withMinimumCollisions D).relClass 1 x y u + (withMinimumCollisions D).relClass 1 z 0 v
  rw [sharedRigidBinary_otherArity_class, sharedRigidBinary_otherArity_class]

private def minimumMorseBreakTags (D : Family) :
    Fin 3 × NewAntipodalTrajectory ≃ {u : (withMinimumCollisions D).Broken ![0] 0 // u.1 = wholeUnary} := by
  let f : Fin 3 × NewAntipodalTrajectory → {u : (withMinimumCollisions D).Broken ![0] 0 // u.1 = wholeUnary} :=
    fun a ↦ ⟨toAdaptiveMorseBroken D a.1 a.2, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he := congrArg Subtype.val h
    have hi := congrArg ((withMinimumCollisions D).brokenClass ![0] 0) he
    change (withMinimumCollisions D).brokenClass ![0] 0 (toAdaptiveMorseBroken D i a) =
      (withMinimumCollisions D).brokenClass ![0] 0 (toAdaptiveMorseBroken D j b) at hi
    rw [toAdaptiveMorseBroken_class, toAdaptiveMorseBroken_class] at hi
    have hij := trineDiagonalBasis.injective hi
    subst j
    exact congrArg (Prod.mk i) (adaptiveMorseBroken_injective D i he)
  · rintro ⟨u, hu⟩
    obtain ⟨i, a | upper, ha⟩ := adaptiveLocalBroken_exhaustive D u
    · exact ⟨(i, a), Subtype.ext ha⟩
    · have h := congrArg AInfinityBlock.length
        ((congrArg (fun v : (withMinimumCollisions D).Broken ![0] 0 ↦ v.1) ha).trans hu)
      exact ((by decide : (0 : ℕ) ≠ 1) h).elim

private abbrev MinimumCurvatureBroken (D : Family) :=
  {u : (withSharedRigidBinary D).Broken ![0] 0 // u.1 ≠ wholeUnary}

private def minimumCurvatureBreakTags (D : Family) : Fin 3 × Bool ≃ MinimumCurvatureBroken D := by
  let f : Fin 3 × Bool → MinimumCurvatureBroken D :=
    fun a ↦ ⟨sharedMinimumSelectedCut D a.1 a.2, fun h ↦
      (by decide : (0 : ℕ) ≠ 1) (congrArg AInfinityBlock.length h)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he := congrArg Subtype.val h
    have hi := congrArg ((withSharedRigidBinary D).brokenClass ![0] 0) he
    change (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumSelectedCut D i a) =
      (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumSelectedCut D j b) at hi
    rw [sharedMinimumSelectedCut_class, sharedMinimumSelectedCut_class, target_relClass, target_relClass] at hi
    have hb := congrArg (fun u : (withSharedRigidBinary D).Broken ![0] 0 ↦ u.1.start) he
    change (nodeSlot a).val = (nodeSlot b).val at hb
    have hab : a = b := by cases a <;> cases b <;> simp_all [nodeSlot]
    exact Prod.ext (trineDiagonalBasis.injective hi) hab
  · rintro ⟨⟨b, y, u, v⟩, hb⟩
    rcases unary_block_cases b with rfl | ⟨upper, rfl⟩
    · exact (hb rfl).elim
    rcases u with bad | ⟨u, hu⟩
    · exact ((by decide : (0 : ℕ) ≠ 2) bad.arity).elim
    rcases u with a | (bad | bad)
    · obtain ⟨⟨i, a⟩, ha⟩ := a
      have hy : y = 0 := ha.2
      subst y
      let := sharedMinimumCutBinary_unique D upper
      have hv : v = Sum.inl (sharedMinimumCutBinary upper) := Subsingleton.elim _ _
      have hd : a = Quotient.mk _ (normalizedRaw i) := by
        let := triangleClassFibreUnique i Incidence.axialBasePoint
        exact (TriangleNullaryCarrier.classEquivDisc _).injective (Subsingleton.elim _ _)
      subst v
      subst a
      exact ⟨(i, upper), rfl⟩
    · exact ((by decide : (0 : ℕ) ≠ 2) bad.property.1).elim
    · exact (bad.property.1 rfl).elim

/-- Every physical minimum end identifies with its literal corresponding
broken configuration of the shared selector. -/
def sharedMinimumAttachedEndsEquivBroken (D : Family) :
    MinimumEnd ≃ (withSharedRigidBinary D).Broken ![0] 0 :=
  (Equiv.sigmaSumDistrib (fun _ : Fin 3 ↦ NewAntipodalTrajectory) (fun _ ↦ Bool)).trans
    ((Equiv.sumCongr
      ((Equiv.sigmaEquivProd _ _).trans ((minimumMorseBreakTags D).trans (sharedMinimumUnaryBroken D)))
      ((Equiv.sigmaEquivProd _ _).trans (minimumCurvatureBreakTags D))).trans
      (Equiv.Set.sumCompl {u : (withSharedRigidBinary D).Broken ![0] 0 | u.1 = wholeUnary}))

theorem sharedMinimumAttachedEndsEquivBroken_class (D : Family) (a : MinimumEnd) :
    (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumAttachedEndsEquivBroken D a) =
      minimumEndClass a := by
  obtain ⟨i, s | upper⟩ := a
  · change (withSharedRigidBinary D).brokenClass ![0] 0
      (sharedMinimumUnaryBroken D ⟨toAdaptiveMorseBroken D i s, rfl⟩).val = trineDiagonalBasis i
    rw [sharedMinimumUnaryBroken_class]
    exact toAdaptiveMorseBroken_class D i s
  · change (withSharedRigidBinary D).brokenClass ![0] 0 (sharedMinimumSelectedCut D i upper) =
      trineDiagonalBasis i
    rw [sharedMinimumSelectedCut_class, target_relClass]

/-- The minimum Maslov-two selected compactification has the actual two
antipodal Morse cuts and both ordered infinite-neck cuts per diagonal class. -/
theorem sharedMinimumAttached_actualBoundary (D : Family) :
    PSS.BoundaryCompactification SharedMinimumAttachedClassInterior
      ((withSharedRigidBinary D).brokenClass ![0] 0) := by
  refine compactification_transport (fun _ ↦ Homeomorph.refl _) (sharedMinimumAttachedEndsEquivBroken D).symm
    (fun a ↦ ?_) sharedMinimumAttachedCompactification
  rw [← sharedMinimumAttachedEndsEquivBroken_class, Equiv.apply_symm_apply]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
