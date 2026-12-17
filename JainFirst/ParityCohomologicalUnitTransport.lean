module

public import JainFirst.TorusSplitGenerationTransfer
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology

/-!
# Descent of cohomological units along parity quasi-isomorphisms

A parity A∞ functor that is bijective on Hom cohomology pulls cohomological units
back from its target. The representatives are chosen in even degree. Applying this
to the extended functor gives units on twisted complexes whenever a comparison
from the original category to a strictly unital category has been constructed.

No chain-level unit identity is asserted for the original category.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

universe u v u' v' w

namespace JainFirst.AInfinityCategory.CohomologicalUnits

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}
  (U : C.CohomologicalUnits)

/-- The even cohomology class of a chosen cohomological unit. -/
def unitClass (X : O) : C.HomCohomologyZero X X :=
  ⟨C.cohomologyClass X X (U.cycle X),
    C.mem_cohomologyGrading_iff.mpr ⟨U.cycle X, U.even X, rfl⟩⟩

/-- The source unit acts identically on total Hom cohomology. -/
theorem cohomologyComp_unit_left (X Y : O) (a : C.HomCohomology X Y) :
    C.cohomologyComp X X Y (U.unitClass X) a = a := by
  obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X Y a
  rw [unitClass, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
  exact U.left X Y z

/-- The target unit acts identically on total Hom cohomology. -/
theorem cohomologyComp_unit_right (X Y : O) (a : C.HomCohomology X Y) :
    C.cohomologyComp X Y Y a (U.unitClass Y) = a := by
  obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X Y a
  rw [unitClass, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
  exact U.right X Y z

/-- The unit class is independent of the choice of its cochain representative and unit data. -/
theorem unitClass_eq (V : C.CohomologicalUnits) (X : O) : U.unitClass X = V.unitClass X := by
  apply Subtype.ext
  exact (V.cohomologyComp_unit_right X X (U.unitClass X)).symm.trans
    (U.cohomologyComp_unit_left X X (V.unitClass X))

end JainFirst.AInfinityCategory.CohomologicalUnits

namespace JainFirst.AInfinityCategory.ParityFunctor

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'} (F : C.ParityFunctor D)
  (V : D.CohomologicalUnits)
  (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))

include hF in
private theorem exists_even_unit_preimage (X : O) :
    ∃ z : C.Cycles X X, (z : Q.hom X X) ∈ (Q.grading X X).piece 0 ∧
      F.cohomologyMap X X (C.cohomologyClass X X z) = (V.unitClass (F.obj X)).val := by
  obtain ⟨a, ha⟩ := (F.cohomologyMapAt_bijective X X (hF X X) 0).surjective
    (V.unitClass (F.obj X))
  obtain ⟨z, hz, hza⟩ := C.mem_cohomologyGrading_iff.mp a.property
  exact ⟨z, hz, by rw [hza]; exact congrArg Subtype.val ha⟩

/-- Pull back cohomological units along a functor bijective on every Hom cohomology.
All unit laws follow from injectivity and preservation of composition on cohomology. -/
def pullbackCohomologicalUnits : C.CohomologicalUnits where
  cycle X := Classical.choose (exists_even_unit_preimage F V hF X)
  even X := (Classical.choose_spec (exists_even_unit_preimage F V hF X)).1
  left X Y z := by
    rw [← coe_cyclesComp, ← cohomologyClass_eq_iff]
    apply (hF X Y).injective
    rw [← cohomologyComp_class, F.cohomologyMap_comp,
      (Classical.choose_spec (exists_even_unit_preimage F V hF X)).2]
    exact V.cohomologyComp_unit_left (F.obj X) (F.obj Y) _
  right X Y z := by
    rw [← coe_cyclesComp, ← cohomologyClass_eq_iff]
    apply (hF X Y).injective
    rw [← cohomologyComp_class, F.cohomologyMap_comp,
      (Classical.choose_spec (exists_even_unit_preimage F V hF Y)).2]
    exact V.cohomologyComp_unit_right (F.obj X) (F.obj Y) _

/-- The pulled-back unit maps to the target unit in cohomology. -/
theorem pullbackCohomologicalUnits_isUnital :
    F.IsCohomologicallyUnital (F.pullbackCohomologicalUnits V hF) V := by
  intro X
  exact (Classical.choose_spec (exists_even_unit_preimage F V hF X)).2

/-- A quasi-fully faithful comparison into a strictly unital category supplies
cohomological units on all finite one-sided twisted complexes in the source. -/
def twistedCohomologicalUnitsOfStrictTarget (U : D.StrictUnits) :
    (twistedCategory C).CohomologicalUnits :=
  (twistedFunctor C D F).pullbackCohomologicalUnits (twistedUnits D U)
    (twistedFunctor_cohomologyMap_bijective F hF)

/-- The twisted comparison preserves the units obtained by descent from the strict target. -/
theorem twistedCohomologicalUnitsOfStrictTarget_isUnital (U : D.StrictUnits) :
    (twistedFunctor C D F).IsCohomologicallyUnital
      (F.twistedCohomologicalUnitsOfStrictTarget hF U) (twistedUnits D U) :=
  (twistedFunctor C D F).pullbackCohomologicalUnits_isUnital (twistedUnits D U)
    (twistedFunctor_cohomologyMap_bijective F hF)

end JainFirst.AInfinityCategory.ParityFunctor
