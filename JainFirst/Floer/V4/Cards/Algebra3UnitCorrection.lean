module

public import JainFirst.ParityUnitActionHomotopy
public import JainFirst.Floer.V4.Cards.Algebra2UnitNormalization
import all JainFirst.ParityUnitActionHomotopy
import all JainFirst.AInfinityCohomology

/-!
# Direct off-diagonal unit corrections

The sum of BF7's two odd unit-action homotopies gives an explicit correction operator.
Its equation holds on every cochain. On a closed odd extension edge its value is the
closedness correction for the diagonal pair of cohomological units.
-/

public noncomputable section

open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

/-- The explicit odd correction operator obtained from the two unit-action homotopies. -/
def unitCorrection (X Y : O) : Module.End K (Q.hom X Y) :=
  AInfinityCategory.leftUnitHomotopy C U X Y +
    AInfinityCategory.rightUnitHomotopy C U X Y

/-- The correction equation on all cochains, including the term on their differential. -/
theorem unitCorrection_equation (X Y : O) (a : Q.hom X Y) :
    C.m.differential X Y (unitCorrection C U X Y a) +
        unitCorrection C U X Y (C.m.differential X Y a) =
      C.m.comp X X Y (U.cycle X) a + C.m.comp X Y Y a (U.cycle Y) := by
  have ht (x : Q.hom X Y) : x + x = 0 := by
    rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]
  have hn (x : Q.hom X Y) : -x = x := by
    exact neg_eq_iff_add_eq_zero.mpr (ht x)
  calc
    _ = (C.m.differential X Y (AInfinityCategory.leftUnitHomotopy C U X Y a) +
          AInfinityCategory.leftUnitHomotopy C U X Y (C.m.differential X Y a)) +
        (C.m.differential X Y (AInfinityCategory.rightUnitHomotopy C U X Y a) +
          AInfinityCategory.rightUnitHomotopy C U X Y (C.m.differential X Y a)) := by
      simp only [unitCorrection, LinearMap.add_apply, map_add]
      abel
    _ = (a - C.m.comp X X Y (U.cycle X) a) +
        (a - C.m.comp X Y Y a (U.cycle Y)) := by
      rw [AInfinityCategory.leftUnitHomotopy_equation,
        AInfinityCategory.rightUnitHomotopy_equation]
    _ = _ := by rw [sub_add_sub_comm, ht, zero_sub, hn]

/-- The explicit correction operator reverses parity. -/
theorem unitCorrection_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (unitCorrection C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p a ha
  exact Submodule.add_mem _
    ((AInfinityCategory.leftUnitHomotopy_isHomogeneous C U X Y).map_mem ha)
    ((AInfinityCategory.rightUnitHomotopy_isHomogeneous C U X Y).map_mem ha)

/-- A closed odd edge has this particular even unit correction, with no strict unit input. -/
theorem unitCorrection_closed_odd {X Y : O} (f : C.Cycles X Y)
    (hf : (f : Q.hom X Y) ∈ (Q.grading X Y).piece 1) :
    unitCorrection C U X Y f ∈ (Q.grading X Y).piece 0 ∧
      C.m.differential X Y (unitCorrection C U X Y f) =
        C.m.comp X X Y (U.cycle X) f + C.m.comp X Y Y f (U.cycle Y) := by
  constructor
  · simpa only [CharTwo.add_self_eq_zero] using
      (unitCorrection_isHomogeneous C U X Y).map_mem hf
  · have h := unitCorrection_equation C U X Y f
    rw [LinearMap.mem_ker.mp f.property, map_zero, add_zero] at h
    exact h

end JainFirst.Floer.V4
