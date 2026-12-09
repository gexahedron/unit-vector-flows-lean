module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
public import JainFirst.J0TriangleEvaluation
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.Floer.DiscPotential
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier

/-! The actual collision-compatible nullary carrier transports each class count exactly. -/

public noncomputable section

open Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

/-- An actual one-marked disc with a solution of the collared output
equation, at the very same physical mark. -/
structure TopCollisionNullaryRaw (B : IntegralTrineRelativeSecondHomology) where
  disc : OneMarkedDisc B
  output : TopCollisionNullaryRay
  attached : output.curve ⟨0, le_refl 0⟩ = disc.map.val.eval (disc.mark 0)

namespace TopCollisionNullaryRaw

variable {B : IntegralTrineRelativeSecondHomology}

/-- Every actual solution of this output problem is forced to the top
evaluation by the equation and its asymptotic minimum. -/
theorem eval_eq (a : TopCollisionNullaryRaw B) : a.disc.map.val.eval (a.disc.mark 0) = p₃ :=
  a.attached.symm.trans ((congrFun (topCollisionNullaryRay_unique a.output) _).trans topCollisionNullaryRay_mark)

def attach (u : OneMarkedDisc B) (h : u.map.val.eval (u.mark 0) = p₃) : TopCollisionNullaryRaw B :=
  ⟨u, topCollisionNullaryRay, topCollisionNullaryRay_mark.trans h.symm⟩

def reparametrization (B : IntegralTrineRelativeSecondHomology) : Setoid (TopCollisionNullaryRaw B) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 1 B).comap TopCollisionNullaryRaw.disc

theorem reparametrization_iff (a b : TopCollisionNullaryRaw B) :
    reparametrization B a b ↔ a.disc.Reparametrized b.disc ∧ a.output.curve = b.output.curve := by
  change a.disc.Reparametrized b.disc ↔ _
  exact ⟨fun h ↦ ⟨h, (topCollisionNullaryRay_unique a.output).trans
    (topCollisionNullaryRay_unique b.output).symm⟩, And.left⟩

end TopCollisionNullaryRaw

abbrev TopCollisionNullaryClassFibre (B : IntegralTrineRelativeSecondHomology) :=
  Quotient (TopCollisionNullaryRaw.reparametrization B)

abbrev TopCollisionNullaryEvalFibre (B : IntegralTrineRelativeSecondHomology) :=
  DiscEvaluationFiber (L := triangle) triangleProductStructure B p₃

def topCollisionNullaryClassToDisc (B : IntegralTrineRelativeSecondHomology) :
    TopCollisionNullaryClassFibre B → TopCollisionNullaryEvalFibre B :=
  Quotient.lift (fun u ↦ ⟨Quotient.mk _ u.disc, u.eval_eq⟩)
    (fun _ _ h ↦ Subtype.ext (Quotient.sound h))

/-- All and only the actual one-marked evaluation orbits are retained
after the uniquely determined output ray is attached. -/
def topCollisionNullaryClassEquivDisc (B : IntegralTrineRelativeSecondHomology) :
    TopCollisionNullaryClassFibre B ≃ TopCollisionNullaryEvalFibre B :=
  Equiv.ofBijective (topCollisionNullaryClassToDisc B) ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v h
    apply Quotient.sound
    change u.disc.Reparametrized v.disc
    apply @Quotient.exact _ (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 1 B)
    exact congrArg Subtype.val h, by
    rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := Quotient.exists_rep u
    exact ⟨Quotient.mk _ (TopCollisionNullaryRaw.attach v hu), Subtype.ext rfl⟩⟩

/-- Physical holomorphic rotation preserves the class and sends the new
marked evaluation fibre to the old one, where the unique old ray attaches. -/
def topCollisionNullaryClassEquivSelected (B : IntegralTrineRelativeSecondHomology) :
    TopCollisionNullaryClassFibre B ≃ TriangleNullaryCarrier.ClassFibre B :=
  (topCollisionNullaryClassEquivDisc B).trans
    ((triangleProductEvaluationFiberEquiv B p₃ Incidence.axialBasePoint).trans
      (TriangleNullaryCarrier.classEquivDisc B).symm)

theorem topCollisionNullaryClass_card_eq_selected (B : IntegralTrineRelativeSecondHomology) :
    Nat.card (TopCollisionNullaryClassFibre B) = Nat.card (TriangleNullaryCarrier.ClassFibre B) :=
  Nat.card_congr (topCollisionNullaryClassEquivSelected B)

theorem topCollisionNullaryClass_diagonal_card (i : Fin 3) :
    Nat.card (TopCollisionNullaryClassFibre (trineDiagonalBasis i)) = 1 := by
  let _ := triangleClassFibreUnique i p₃
  rw [Nat.card_congr (topCollisionNullaryClassEquivDisc (trineDiagonalBasis i)), Nat.card_unique]

abbrev TopCollisionNullaryAllMaslovTwo :=
  Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2},
    TopCollisionNullaryClassFibre B.val

/-- The full actual Maslov-two fibre, with all integral labels, has the
same count as the previous fixed nullary quotient. -/
def topCollisionNullaryAllEquivSelected :
    TopCollisionNullaryAllMaslovTwo ≃ TriangleNullaryCarrier.AllMaslovTwoFibre :=
  Equiv.sigmaCongrRight (fun B ↦ topCollisionNullaryClassEquivSelected B.val)

theorem topCollisionNullaryAllEquivSelected_class (a : TopCollisionNullaryAllMaslovTwo) :
    (topCollisionNullaryAllEquivSelected a).1.val = a.1.val := by
  cases a
  rfl

theorem topCollisionNullaryAll_card : Nat.card TopCollisionNullaryAllMaslovTwo = 3 :=
  (Nat.card_congr topCollisionNullaryAllEquivSelected).trans card_allMaslovTwo

/-- The retained positive leaf itself, with the checked collared output ray. -/
def topCollisionNullaryNormalized (i : Fin 3) : TopCollisionNullaryRaw (trineDiagonalBasis i) :=
  TopCollisionNullaryRaw.attach (topCollisionDisc i) (topCollisionDisc_eval i)

theorem topCollisionNullaryNormalized_leaf (i : Fin 3) (upper : Bool) :
    (topCollisionTarget i upper).tree.component ⟨1, by change 1 < (1 : ℕ) + 1; decide⟩ =
      .disc (topCollisionNullaryNormalized i).disc.map := by
  rfl

theorem topCollisionNullaryNormalized_mark (i : Fin 3) (upper : Bool) :
    (topCollisionNullaryNormalized i).output.curve ⟨0, le_refl 0⟩ =
      (topCollisionTarget i upper).tree.eval := by
  rw [(topCollisionTarget_eval i upper).1]
  exact topCollisionNullaryRay_mark

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
