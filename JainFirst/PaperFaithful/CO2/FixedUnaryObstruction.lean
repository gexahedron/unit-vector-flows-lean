module

public import JainFirst.TwistedUnits
public import JainFirst.HomotopyUnitPair
import all JainFirst.CurvedAInfinity
import all JainFirst.TwistedUnits
import all JainFirst.HomotopyUnitPair
import Mathlib.Tactic.FinCases

/-!
# Acyclic objects obstruct strictification with a fixed unary operation

The complex `k_even -> k_odd`, with differential `(a,b) -> (0,a)`, is acyclic.
With zero higher operations it is cohomologically unital, with unit representative
zero. It has no nonzero closed even vector. Consequently no category on this graded
quiver with that unary operation can have a strict unit. A general strictification
must handle zero unit classes by changing or stabilizing the chain model.
-/

public noncomputable section

open TauCeti LinearMap

namespace JainFirst.PaperFaithful.CO2.FixedUnaryObstruction

set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k]

/-- An even and an odd scalar coordinate. -/
@[expose] def grading : InternalGrading k (k × k) (ZMod 2) :=
  (HomotopyUnitPair.concentrated 0).prod (HomotopyUnitPair.concentrated 1)

private theorem mem_grading (p : ZMod 2) (a : k × k) :
    a ∈ (grading k).piece p ↔ (p = 0 ∨ a.1 = 0) ∧ (p = 1 ∨ a.2 = 0) := by
  simp only [grading, InternalGrading.prod_piece, Submodule.mem_prod,
    HomotopyUnitPair.mem_concentrated_iff]

/-- One object with this two-term Hom complex and a common ambient module. -/
@[expose] def quiver : ParityLinearQuiver k Unit where
  hom _ _ := ModuleCat.of k (k × k)
  grading _ _ := grading k
  ambient := ModuleCat.of k (k × k)
  ι _ _ := LinearMap.id
  π _ _ := LinearMap.id
  π_ι _ _ _ := rfl

/-- The acyclic odd differential, directed from the even coordinate to the odd one. -/
@[expose] def differential : Module.End k (k × k) where
  toFun a := (0, a.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

set_option allowUnsafeReducibility true in
attribute [local reducible] quiver grading differential

private def operations : (quiver k).Operations
  | 0, _ => 0
  | 1, _ => MultilinearMap.ofSubsingleton (RingHom.id k) (k × k) (k × k) 0
      (differential k)
  | _ + 2, _ => 0

private theorem operations_ne_one {n : ℕ} (hn : n ≠ 1) (X : Fin (n + 1) → Unit) :
    operations k n X = 0 := by
  match n with
  | 0 => rfl
  | 1 => exact (hn rfl).elim
  | _ + 2 => rfl

private theorem extend_ne_one {n : ℕ} (hn : n ≠ 1) (X : Fin (n + 1) → Unit)
    (x : Fin n → k × k) : (operations k).extend X x = 0 := by
  rw [ParityLinearQuiver.Operations.extend_apply, operations_ne_one k hn]
  rfl

private theorem extend_one (X : Fin 2 → Unit) (x : Fin 1 → k × k) :
    (operations k).extend X x = differential k (x 0) := by
  rw [ParityLinearQuiver.Operations.extend_apply]
  rfl

private theorem stasheff_zero (n : ℕ) (X : Fin (n + 1) → Unit) :
    (operations k).stasheff X = 0 := by
  classical
  apply MultilinearMap.ext
  intro x
  rw [ParityLinearQuiver.Operations.stasheff_apply, zero_apply]
  apply Finset.sum_eq_zero
  intro B _
  by_cases hi : B.length = 1
  · by_cases ho : B.outerArity = 1
    · have hn : n = 1 := by
        have := B.arity
        dsimp [AInfinityBlock.outerArity] at ho
        omega
      subst n
      rcases B with ⟨r, p⟩
      have hr : r = 1 := Fin.ext hi
      subst r
      have hp : p = 0 := by
        apply Fin.ext
        simp
      subst p
      rw [ParityLinearQuiver.Operations.insertion_apply]
      change differential k (differential k (x 0)) = 0
      simp [differential]
    · rw [ParityLinearQuiver.Operations.insertion_apply, extend_ne_one k ho]
  · rw [ParityLinearQuiver.Operations.insertion_apply, extend_ne_one k hi,
      ← ParityLinearQuiver.Operations.outerLinear_apply, map_zero]

variable [CharP k 2]

/-- The actual unary-only A-infinity category in the counterexample. -/
def category : AInfinityCategory (quiver k) where
  m := operations k
  respectsGrading n X p x hx := by
    match n with
    | 0 => exact Submodule.zero_mem _
    | 1 =>
      have h := (mem_grading k (p 0) (x 0)).mp (hx 0)
      change differential k (x 0) ∈ (grading k).piece
        ((∑ i : Fin 1, p i) + (2 - (1 : ℕ) : ZMod 2))
      rw [Fin.sum_univ_one, show (2 - (1 : ℕ) : ZMod 2) = 1 by decide, mem_grading]
      change (p 0 + 1 = 0 ∨ (0 : k) = 0) ∧ (p 0 + 1 = 1 ∨ (x 0).1 = 0)
      rcases h.1 with hp | ha
      · exact ⟨Or.inr rfl, Or.inl (by rw [hp, zero_add])⟩
      · exact ⟨Or.inr rfl, Or.inr ha⟩
    | _ + 2 => exact Submodule.zero_mem _
  curvature_zero _ := rfl
  stasheff := stasheff_zero k

/-- Its unary operation is the specified acyclic differential. -/
theorem category_differential (X Y : Unit) :
    (category k).m.differential X Y = differential k := by
  apply LinearMap.ext
  intro a
  rfl

private theorem cycle_first_zero (C : AInfinityCategory (quiver k))
    (hd : ∀ X Y, C.m.differential X Y = differential k) (X Y : Unit) (a : C.Cycles X Y) :
    a.val.1 = 0 := by
  have h := LinearMap.mem_ker.mp a.property
  rw [hd] at h
  exact congrArg Prod.snd h

/-- Every category with this unary complex has zero as a cohomological unit. -/
def zeroCohomologicalUnits (C : AInfinityCategory (quiver k))
    (hd : ∀ X Y, C.m.differential X Y = differential k) : C.CohomologicalUnits where
  cycle _ := ⟨0, by simp⟩
  even _ := Submodule.zero_mem _
  left X Y a := by
    rw [map_zero, LinearMap.zero_apply, zero_sub, hd]
    refine ⟨(-a.val.2, 0), ?_⟩
    have ha := cycle_first_zero k C hd X Y a
    apply Prod.ext
    · simpa using congrArg Neg.neg ha.symm
    · rfl
  right X Y a := by
    rw [map_zero, zero_sub, hd]
    refine ⟨(-a.val.2, 0), ?_⟩
    have ha := cycle_first_zero k C hd X Y a
    apply Prod.ext
    · simpa using congrArg Neg.neg ha.symm
    · rfl

/-- Keeping this graded quiver and unary differential makes strict units impossible. -/
theorem no_strictUnits_fixed_unary (C : AInfinityCategory (quiver k))
    (hd : ∀ X Y, C.m.differential X Y = differential k) : ¬Nonempty C.StrictUnits := by
  rintro ⟨U⟩
  have hc := U.differential_unit ()
  rw [hd] at hc
  have h₁ : (U.unit ()).1 = 0 := congrArg Prod.snd hc
  have he := U.even ()
  have h₂ : (U.unit ()).2 = 0 := by
    simpa [quiver, grading, InternalGrading.prod_piece,
      Submodule.mem_prod, HomotopyUnitPair.mem_concentrated_iff] using he
  have hu : U.unit () = 0 := Prod.ext h₁ h₂
  have h := U.unit_comp () () (1, 0)
  rw [hu, map_zero, LinearMap.zero_apply] at h
  exact one_ne_zero (congrArg Prod.fst h).symm

/-- A concrete cohomologically unital category has no strict unit on its fixed complex. -/
theorem cohomologically_unital_not_strict :
    Nonempty (category k).CohomologicalUnits ∧ ¬Nonempty (category k).StrictUnits :=
  ⟨⟨zeroCohomologicalUnits k (category k) (category_differential k)⟩,
    no_strictUnits_fixed_unary k (category k) (category_differential k)⟩

end JainFirst.PaperFaithful.CO2.FixedUnaryObstruction
