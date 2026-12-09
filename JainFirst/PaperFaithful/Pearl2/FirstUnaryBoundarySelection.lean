module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection

/-!
# The actual local unary ends in one operation family

The minimum binary and the nullary slots take the collision pieces.
The unary slots keep the earlier actual first-positive and pure-flow
pieces, so both kinds of ends live in one literal broken fibre.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryOperationSelection FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev AntipodalTrajectory := trineShearMorseField_adapted.morseTrajectorySlice
  (trineShearMorsePoint 1) (trineShearMorsePoint 0)

private def unaryModuliEquiv (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    {n : ℕ} (hn : n = 1) (x : Fin n → Fin 4) (z : Fin 4) :
    (withLocalEntries D discs).moduli n x z ≃ (withCollisionEntries D discs).moduli n x z where
  toFun a := .inr (.inr ⟨a, by simpa only [hn] using (one_ne_zero : (1 : ℕ) ≠ 0),
    fun h ↦ (by decide : (1 : ℕ) ≠ 2) (hn.symm.trans h.1)⟩)
  invFun
    | .inl a => ((one_ne_zero : (1 : ℕ) ≠ 0) (hn.symm.trans a.property.1)).elim
    | .inr (.inl y) => ((by decide : (1 : ℕ) ≠ 2) (hn.symm.trans y.property.1)).elim
    | .inr (.inr a) => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => ((one_ne_zero : (1 : ℕ) ≠ 0) (hn.symm.trans a.property.1)).elim
    | .inr (.inl y) => ((by decide : (1 : ℕ) ≠ 2) (hn.symm.trans y.property.1)).elim
    | .inr (.inr _) => rfl

/-- Both literal unary pieces of the actual antipodal end in the same family
which contains the binary/nullary collisions. -/
def toMorseBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (u : AntipodalTrajectory) : (withCollisionEntries D discs).Broken ![0] 0 :=
  let a := toSelectedBroken D discs i u
  ⟨a.1, a.2.1,
    unaryModuliEquiv D discs (n := a.1.length) rfl _ _ a.2.2.1,
    unaryModuliEquiv D discs (n := a.1.outerArity) rfl _ _ a.2.2.2⟩

theorem toMorseBroken_class (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (u : AntipodalTrajectory) :
    (withCollisionEntries D discs).brokenClass ![0] 0 (toMorseBroken D discs i u) =
      trineDiagonalBasis i := by
  change (withLocalEntries D discs).brokenClass ![0] 0 (toSelectedBroken D discs i u) = _
  exact toSelectedBroken_class D discs i u

private def forgetUnaryBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (a : (withCollisionEntries D discs).Broken ![0] 0)
    (h₁ : a.1.length = 1) (h₂ : a.1.outerArity = 1) :
    (withLocalEntries D discs).Broken ![0] 0 :=
  ⟨a.1, a.2.1, (unaryModuliEquiv D discs h₁ _ _).symm a.2.2.1,
    (unaryModuliEquiv D discs h₂ _ _).symm a.2.2.2⟩

theorem toMorseBroken_injective (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : Injective (toMorseBroken D discs i) := by
  intro u v h
  apply toSelectedBroken_injective D discs i
  have h₁ : (toMorseBroken D discs i u).1.length = 1 := rfl
  have h₂ : (toMorseBroken D discs i u).1.outerArity = 1 := rfl
  have hf := congrArg (fun a : {a : (withCollisionEntries D discs).Broken ![0] (0 : Fin 4) //
      a.1.length = 1 ∧ a.1.outerArity = 1} ↦ forgetUnaryBroken D discs a.val a.property.1 a.property.2)
    (Subtype.ext h : (⟨toMorseBroken D discs i u, h₁, h₂⟩ : {a : (withCollisionEntries D discs).Broken ![0] (0 : Fin 4) //
      a.1.length = 1 ∧ a.1.outerArity = 1}) = ⟨toMorseBroken D discs i v, rfl, rfl⟩)
  exact hf

/-- The actual local end map in the common operation family. -/
def toLocalUnaryBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : AntipodalTrajectory ⊕ Bool → (withCollisionEntries D discs).Broken ![0] 0 :=
  Sum.elim (toMorseBroken D discs i) (toCollisionBroken D discs i)

theorem toLocalUnaryBroken_class (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (u : AntipodalTrajectory ⊕ Bool) :
    (withCollisionEntries D discs).brokenClass ![0] 0 (toLocalUnaryBroken D discs i u) =
      trineDiagonalBasis i := by
  cases u with
  | inl a => exact toMorseBroken_class D discs i a
  | inr upper => exact toCollisionBroken_class D discs i upper

theorem toLocalUnaryBroken_injective (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : Injective (toLocalUnaryBroken D discs i) := by
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl b => exact congrArg Sum.inl (toMorseBroken_injective D discs i h)
    | inr b =>
      have hlen := congrArg (fun q : (withCollisionEntries D discs).Broken ![0] (0 : Fin 4) ↦ q.1.length) h
      exact (one_ne_zero (show (1 : ℕ) = 0 from hlen)).elim
  | inr a =>
    cases v with
    | inl b =>
      have hlen := congrArg (fun q : (withCollisionEntries D discs).Broken ![0] (0 : Fin 4) ↦ q.1.length) h
      exact (zero_ne_one (show (0 : ℕ) = 1 from hlen)).elim
    | inr b => exact congrArg Sum.inr (toCollisionBroken_injective D discs i h)

/-- The local geometric image has four ends in each diagonal class. -/
theorem selected_local_unary_end_count
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    Nat.card (Set.range (toLocalUnaryBroken D discs i)) = 4 := by
  let e : AntipodalTrajectory ≃ Bool := (unaryEquivSlice 0 1 rfl).symm.trans (unaryEquivBool 0 1 rfl)
  refine (Nat.card_congr (Equiv.ofInjective _ (toLocalUnaryBroken_injective D discs i)).symm).trans ?_
  exact (Nat.card_congr (e.sumCongr (Equiv.refl Bool))).trans (by simp [Nat.card_eq_fintype_card])

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
