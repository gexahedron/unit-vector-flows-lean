module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionY
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionY
import all JainFirst.CurvedAInfinity
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The two literal top curvature insertions for the collared binary and nullary pieces. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

def TopCollisionBinarySlot (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) : Prop :=
  z = 3 ∧ ∃ h : n = 2, ∃ upper : Bool, ∀ j, x j = topCollisionBinaryInputs upper (Fin.cast h j)

/-- The changed nullary piece and both ordered, actual binary top pieces
enter one selector. All other slots use the previous selected carriers. -/
@[expose] def withTopCollisionPieces (D : Family) : Family where
  moduli n x z :=
    {_a : TopCollisionBinaryY // TopCollisionBinarySlot n x z} ⊕
      {_a : (withTopCollisionNullary D).moduli n x z // ¬ TopCollisionBinarySlot n x z}
  relClass n x z := Sum.elim (fun _ ↦ 0) (fun a ↦ (withTopCollisionNullary D).relClass n x z a.val)

def topBinarySlotEquiv (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : TopCollisionBinarySlot n x z) :
    (withTopCollisionPieces D).moduli n x z ≃ TopCollisionBinaryY where
  toFun
    | .inl a => a.val
    | .inr a => (a.property h).elim
  invFun a := .inl ⟨a, h⟩
  left_inv
    | .inl _ => rfl
    | .inr a => (a.property h).elim
  right_inv _ := rfl

theorem topBinarySlot_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : TopCollisionBinarySlot n x z) (u : (withTopCollisionPieces D).moduli n x z) :
    (withTopCollisionPieces D).relClass n x z u = 0 := by
  cases u with
  | inl _ => rfl
  | inr a => exact (a.property h).elim

theorem topBinarySlot_card (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : TopCollisionBinarySlot n x z) :
    Nat.card ((withTopCollisionPieces D).moduli n x z) = 1 :=
  (Nat.card_congr (topBinarySlotEquiv D n x z h)).trans topCollisionBinaryY_card

def topPiecesOtherEquiv (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬TopCollisionBinarySlot n x z) :
    (withTopCollisionNullary D).moduli n x z ≃ (withTopCollisionPieces D).moduli n x z where
  toFun a := .inr ⟨a, h⟩
  invFun
    | .inl a => (h a.property).elim
    | .inr a => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => (h a.property).elim
    | .inr _ => rfl

theorem topPiecesOtherEquiv_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬TopCollisionBinarySlot n x z) (a : (withTopCollisionNullary D).moduli n x z) :
    (withTopCollisionPieces D).relClass n x z (topPiecesOtherEquiv D n x z h a) =
      (withTopCollisionNullary D).relClass n x z a := by
  rfl

abbrev topCurvatureBlock (upper : Bool) : AInfinityBlock 1 := ⟨0, nodeSlot upper⟩

private theorem topCurvatureBlock_outerSlot (upper : Bool) :
    TopCollisionBinarySlot (topCurvatureBlock upper).outerArity
      ((topCurvatureBlock upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] 0) 3 := by
  have h : (topCurvatureBlock upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] 0 =
      (topCurvatureBlock upper).replaceInputs ![3] 0 :=
    (topCurvatureBlock upper).map_replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ())
      (fun _ _ z ↦ z) ![3] (0 : Fin 4)
  rw [h]
  refine ⟨rfl, FirstUnaryMarkCollision.block_outer_arity upper, upper, ?_⟩
  intro j
  cases upper <;> fin_cases j <;> rfl

private theorem noBinaryAtZero (x : Fin 0 → Fin 4) (z : Fin 4) : ¬TopCollisionBinarySlot 0 x z := by
  rintro ⟨_, h, _, _⟩
  omega

/-- A literal broken curvature configuration of the fixed top slot, with
the exact retained leaf and the ordered constant-root Y. -/
def topCurvatureBroken (D : Family) (i : Fin 3) (upper : Bool) :
    (withTopCollisionPieces D).Broken ![3] 3 :=
  ⟨topCurvatureBlock upper, 0,
    .inr ⟨.inl ⟨⟨i, Quotient.mk _ (topCollisionNullaryNormalized i)⟩, rfl, rfl⟩, noBinaryAtZero _ _⟩,
    .inl ⟨topCollisionBinaryY, topCurvatureBlock_outerSlot upper⟩⟩

theorem topCurvatureBroken_class (D : Family) (i : Fin 3) (upper : Bool) :
    (withTopCollisionPieces D).brokenClass ![3] 3 (topCurvatureBroken D i upper) = trineDiagonalBasis i := by
  change trineDiagonalBasis i + 0 = trineDiagonalBasis i
  exact add_zero _

theorem topCurvatureBroken_matches_target_class (D : Family) (i : Fin 3) (upper : Bool) :
    (withTopCollisionPieces D).brokenClass ![3] 3 (topCurvatureBroken D i upper) =
      (AdaptiveUnary.topCollisionTarget i upper).tree.relClass := by
  rw [topCurvatureBroken_class, AdaptiveUnary.topCollisionTarget_class]

theorem topCurvatureBroken_injective (D : Family) :
    Injective (fun a : Fin 3 × Bool ↦ topCurvatureBroken D a.1 a.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := congrArg ((withTopCollisionPieces D).brokenClass ![3] 3) h
  rw [topCurvatureBroken_class, topCurvatureBroken_class] at hi
  have hs := congrArg (fun u : (withTopCollisionPieces D).Broken ![3] 3 ↦ u.1.start) h
  change (nodeSlot a).val = (nodeSlot b).val at hs
  have hb : a = b := by cases a <;> cases b <;> simp_all [nodeSlot]
  exact Prod.ext (trineDiagonalBasis.injective hi) hb

abbrev TopCurvatureBroken (D : Family) :=
  {u : (withTopCollisionPieces D).Broken ![3] 3 // u.1.length = 0}

/-- The whole zero-length insertion branch consists of the actual top
nullary leaf and the actual binary Y at either ordered input. -/
def topCurvatureBrokenEquiv (D : Family) : Fin 3 × Bool ≃ TopCurvatureBroken D := by
  let pack : Fin 3 × Bool → TopCurvatureBroken D := fun a ↦ ⟨topCurvatureBroken D a.1 a.2, rfl⟩
  refine Equiv.ofBijective pack ⟨fun _ _ h ↦ topCurvatureBroken_injective D (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨l, j⟩, y, u, v⟩, h⟩
  have hl : l = (0 : Fin 2) := Fin.ext h
  subst l
  obtain ⟨upper, hu⟩ : ∃ upper : Bool, j = nodeSlot upper := by
    change Fin 2 at j
    fin_cases j <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
  subst j
  rcases u with bad | ⟨u, _⟩
  · exact (noBinaryAtZero _ _ bad.property).elim
  rcases u with a | (bad | bad)
  · obtain ⟨⟨i, a⟩, ha⟩ := a
    have hy : y = 0 := ha.2
    subst y
    rcases v with v | bad
    · obtain ⟨w, _⟩ := v
      rw [topCollisionBinaryY_unique w]
      let _ := triangleClassFibreUnique i (trineShearMorsePoint 3)
      have hh : a = Quotient.mk _ (topCollisionNullaryNormalized i) := by
        apply (topCollisionNullaryClassEquivDisc (trineDiagonalBasis i)).injective
        exact Subsingleton.elim _ _
      rw [hh]
      exact ⟨(i, upper), rfl⟩
    · exact (bad.property (topCurvatureBlock_outerSlot upper)).elim
  · exact ((by decide : (0 : ℕ) ≠ 2) bad.property.1).elim
  · exact (bad.property.1 rfl).elim

theorem topCurvatureBrokenEquiv_class (D : Family) (a : Fin 3 × Bool) :
    (withTopCollisionPieces D).brokenClass ![3] 3 (topCurvatureBrokenEquiv D a).val =
      trineDiagonalBasis a.1 := by
  exact topCurvatureBroken_class D a.1 a.2

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
