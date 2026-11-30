module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumPaperNullary
import all JainFirst.Floer.DiscPotential
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection

/-! Install the top-compatible nullary fibre while preserving every selected rigid class count. -/

public noncomputable section

open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

abbrev TopCollisionNullaryFibre := Σ i : Fin 3, TopCollisionNullaryClassFibre (trineDiagonalBasis i)

private theorem everyTopCollisionNullaryClass_diagonal (a : TopCollisionNullaryAllMaslovTwo) :
    ∃ i : Fin 3, a.1.val = trineDiagonalBasis i := by
  obtain ⟨B, u⟩ := a
  obtain ⟨r, rfl⟩ := Quotient.exists_rep u
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support r.disc.map (r.disc.class_eq.symm ▸ B.property)
  exact ⟨i, r.disc.class_eq.symm.trans hi⟩

private def topNullaryIndexInclusion (a : TopCollisionNullaryFibre) : TopCollisionNullaryAllMaslovTwo :=
  ⟨⟨trineDiagonalBasis a.1, trineRelativeMaslov_diagonalBasis a.1⟩, a.2⟩

/-- This is the whole actual Maslov-two carrier, indexed by its literal
diagonal class. Every physical quotient member enters the selected fibre. -/
def topCollisionNullaryPartition : TopCollisionNullaryFibre ≃ TopCollisionNullaryAllMaslovTwo := by
  refine Equiv.ofBijective topNullaryIndexInclusion ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i = j := trineDiagonalBasis.injective
      (congrArg (fun u : TopCollisionNullaryAllMaslovTwo ↦ u.1.val) h)
    subst j
    have he : a = b := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk i) he
  · rintro ⟨B, u⟩
    obtain ⟨i, hi⟩ := everyTopCollisionNullaryClass_diagonal ⟨B, u⟩
    have hB : B = ⟨trineDiagonalBasis i, trineRelativeMaslov_diagonalBasis i⟩ := Subtype.ext hi
    let F (a : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2}) :=
      TopCollisionNullaryClassFibre a.val
    refine ⟨⟨i, cast (congrArg F hB) u⟩, ?_⟩
    cases hB
    rfl

theorem topCollisionNullaryPartition_class (a : TopCollisionNullaryFibre) :
    (topCollisionNullaryPartition a).1.val = trineDiagonalBasis a.1 := by
  cases a
  rfl

/-- Change the actual nullary output equation and its attached disc.
This has the same physical unary carriers and the same explicit complement. -/
@[expose] def withTopCollisionNullary (D : Family) : Family where
  moduli n x z := {_a : TopCollisionNullaryFibre // n = 0 ∧ z = 0} ⊕
    ({_a : MinimumY // MinimumBinarySlot n x z} ⊕
      {_a : (withAdaptivePureUnary D).moduli n x z // n ≠ 0 ∧ ¬ MinimumBinarySlot n x z})
  relClass n x z := Sum.elim (fun a ↦ trineDiagonalBasis a.val.1)
    (Sum.elim (fun _ ↦ 0) (fun a ↦ (withAdaptivePureUnary D).relClass n x z a.val))

def topCollisionNullaryFibreEquivSelected : TopCollisionNullaryFibre ≃ TriangleNullaryCarrier.Fibre :=
  Equiv.sigmaCongrRight (fun i ↦ topCollisionNullaryClassEquivSelected (trineDiagonalBasis i))

/-- The only changed summand is transported by the actual marked-disc
rotation and the uniquely determined gradient-ray attachments. -/
def withTopCollisionNullaryEquiv (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) :
    (withTopCollisionNullary D).moduli n x z ≃ (withMinimumCollisions D).moduli n x z :=
  Equiv.sumCongr (topCollisionNullaryFibreEquivSelected.subtypeEquiv (fun _ ↦ Iff.rfl)) (Equiv.refl _)

theorem withTopCollisionNullaryEquiv_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (a : (withTopCollisionNullary D).moduli n x z) :
    (withMinimumCollisions D).relClass n x z (withTopCollisionNullaryEquiv D n x z a) =
      (withTopCollisionNullary D).relClass n x z a := by
  cases a <;> rfl

/-- All the previously enumerated rigid class cardinalities survive this
literal change of the nullary output data. -/
theorem withTopCollisionNullary_class_card (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withTopCollisionNullary D).moduli n x z //
      (withTopCollisionNullary D).relClass n x z a = B} =
      Nat.card {a : (withMinimumCollisions D).moduli n x z //
        (withMinimumCollisions D).relClass n x z a = B} := by
  apply Nat.card_congr ((withTopCollisionNullaryEquiv D n x z).subtypeEquiv (fun a ↦ ?_))
  rw [withTopCollisionNullaryEquiv_class]

theorem withTopCollisionNullary_finite (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) :
    (withTopCollisionNullary D).FiniteFibres := by
  intro n x z
  let _ := hf n x z
  exact Finite.of_equiv _ (withTopCollisionNullaryEquiv D n x z).symm

theorem withTopCollisionNullary_counts (D : Family) (hf : (withMinimumCollisions D).FiniteFibres)
    (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) :
    ((withTopCollisionNullary D).counts (withTopCollisionNullary_finite D hf)).singleCoeff x z =
      ((withMinimumCollisions D).counts hf).singleCoeff x z := by
  ext B
  simp only [Pearl.OperationFamily.counts_coefficient, withTopCollisionNullary_class_card]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
