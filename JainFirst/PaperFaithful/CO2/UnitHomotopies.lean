module

public import JainFirst.ParityUnitActionHomotopy
import all JainFirst.ParityUnitActionHomotopy

/-!
# Algebraic forgetting-unit homotopies in the counted convention

The existing parity contraction constructs odd homotopies for both unit actions.
Here their signs are matched to the counted CO contract, whose right side is the
unit action minus the identity. No new geometric forgetting-mark family is needed
for this algebraic existence theorem. Identifying a specified geometric count with
these choices is a separate comparison.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u}
  {Q : JainFirst.ParityLinearQuiver.{u, v, w} k O}
  (C : JainFirst.AInfinityCategory Q) (U : C.CohomologicalUnits)

/-- The left unit-action homotopy in the counted CO sign convention. -/
def leftUnitHomotopy (X Y : O) : Module.End k (Q.hom X Y) :=
  -C.leftUnitHomotopy U X Y

/-- The right unit-action homotopy in the counted CO sign convention. -/
def rightUnitHomotopy (X Y : O) : Module.End k (Q.hom X Y) :=
  -C.rightUnitHomotopy U X Y

/-- The left unit-action boundary equation holds on all cochains. -/
theorem leftUnitHomotopy_equation (X Y : O) (a : Q.hom X Y) :
    C.m.differential X Y (leftUnitHomotopy C U X Y a) +
      leftUnitHomotopy C U X Y (C.m.differential X Y a) =
        C.m.comp X X Y (U.cycle X) a - a := by
  simp only [leftUnitHomotopy, LinearMap.neg_apply, map_neg, ← neg_add,
    C.leftUnitHomotopy_equation, neg_sub]

/-- The right unit-action boundary equation holds on all cochains. -/
theorem rightUnitHomotopy_equation (X Y : O) (a : Q.hom X Y) :
    C.m.differential X Y (rightUnitHomotopy C U X Y a) +
      rightUnitHomotopy C U X Y (C.m.differential X Y a) =
        C.m.comp X Y Y a (U.cycle Y) - a := by
  simp only [rightUnitHomotopy, LinearMap.neg_apply, map_neg, ← neg_add,
    C.rightUnitHomotopy_equation, neg_sub]

/-- Both algebraic forgetting-unit homotopies have the required odd parity. -/
theorem unitHomotopies_odd (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (leftUnitHomotopy C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) ∧
    TauCeti.LinearMap.IsHomogeneous (rightUnitHomotopy C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) := by
  constructor
  · apply TauCeti.LinearMap.isHomogeneous_def.mpr
    intro p a ha
    exact Submodule.neg_mem _ ((C.leftUnitHomotopy_isHomogeneous U X Y).map_mem ha)
  · apply TauCeti.LinearMap.isHomogeneous_def.mpr
    intro p a ha
    exact Submodule.neg_mem _ ((C.rightUnitHomotopy_isHomogeneous U X Y).map_mem ha)

end JainFirst.PaperFaithful.CO2
