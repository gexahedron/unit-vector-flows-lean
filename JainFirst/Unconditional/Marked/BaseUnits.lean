module

public import JainFirst.TorusSplitGenerationTransfer
public import JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.Envelope

/-!
# Base unit preservation, object by object (package P-UT)

`V4.UnitPreservingHomotopy C D F U V` is a conjunction over objects. At an object where
`F.cohomologyMap X X` is surjective, the clause is automatic: the image of the unit class is
a right unit for the whole target endomorphism cohomology, hence equals the target unit.

For the literal source category (objects `V2.Label`), the clause at `.torus` therefore
follows from Gate 9's bijectivity of `F.cohomologyMap .torus .torus`; the clauses at
`.vertex` and `.edge` remain geometric (mixed right unit laws, package G-MIX).
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.AInfinityCategory

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'} (F : C.ParityFunctor D)
  (U : C.CohomologicalUnits) (V : D.CohomologicalUnits)

/-- At one object with surjective endomorphism cohomology map, the unit class is preserved. -/
theorem cohomologyMap_unit_of_surjective_at (X : O)
    (h : Function.Surjective (F.cohomologyMap X X)) :
    F.cohomologyMap X X (C.cohomologyClass X X (U.cycle X)) =
      D.cohomologyClass (F.obj X) (F.obj X) (V.cycle (F.obj X)) := by
  let e := C.cohomologyClass X X (U.cycle X)
  let E := D.cohomologyClass (F.obj X) (F.obj X) (V.cycle (F.obj X))
  obtain ⟨a, ha⟩ := h E
  have he : C.cohomologyComp X X X e a = a := by
    obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X X a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.left X X z
  have hE : D.cohomologyComp _ _ _ (F.cohomologyMap X X e) E =
      F.cohomologyMap X X e := by
    obtain ⟨z, hz⟩ := D.cohomologyClass_surjective _ _ (F.cohomologyMap X X e)
    rw [← hz, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact V.right _ _ z
  have hc := F.cohomologyMap_comp e a
  rw [he, ha] at hc
  exact hE.symm.trans hc.symm

/-- The explicit homotopy form of the same statement, as in `Floer.V4.UnitPreservingHomotopy`. -/
theorem exists_unitHomotopy_of_surjective_at (X : O)
    (h : Function.Surjective (F.cohomologyMap X X)) :
    ∃ b : Q'.hom (F.obj X) (F.obj X),
      D.m.differential _ _ b = F.component.first X X (U.cycle X).val -
        (V.cycle (F.obj X)).val := by
  have hc := cohomologyMap_unit_of_surjective_at F U V X h
  rw [ParityFunctor.cohomologyMap_class] at hc
  exact (D.cohomologyClass_eq_iff _ _ (F.mapCycle (U.cycle X)) _).mp hc

/-- Unit preservation is checked object by object: the torus clause from surjectivity there,
every other object by a separately supplied homotopy. -/
theorem unitPreservingHomotopy_of_surjective_at (A : O)
    (hA : Function.Surjective (F.cohomologyMap A A))
    (hother : ∀ X, X ≠ A → ∃ b : Q'.hom (F.obj X) (F.obj X),
      D.m.differential _ _ b = F.component.first X X (U.cycle X).val -
        (V.cycle (F.obj X)).val) :
    Floer.V4.UnitPreservingHomotopy C D F U V := by
  intro X
  by_cases hX : X = A
  · subst hX
    exact exists_unitHomotopy_of_surjective_at F U V X hA
  · exact hother X hX

end JainFirst.Unconditional.Marked
