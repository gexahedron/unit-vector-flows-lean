module

public import JainFirst.PaperFaithful.CO.Units
public import JainFirst.PaperFaithful.CO2.UnitHomotopies
import all JainFirst.PaperFaithful.CO.Units
import all JainFirst.PaperFaithful.CO2.UnitHomotopies
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.FloerCountData
import all JainFirst.ParityCohomologicalUnitTransport

/-!
# Forgetting-unit homotopies for the actual nullary CO count

Only the cohomological unit laws on cycles are needed from the counted construction.
The algebra constructs odd linear action homotopies on every cochain. In particular,
CE09 need not independently construct geometric all-cochain forgetting-unit maps
merely to obtain the two unit-action primitives used by the comparison layer.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful.CO

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (P : DiscChoices D) {A R : Type} [Field R] [CharP R 2]
  (incidence : A → Set M) (a0 : A) (f : IncidenceFinite D P incidence)
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)
  (hpar : CO.CountParity D P incidence f w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree))
  (hb : ∀ X, ClosedOpenBoundary D P incidence f w C X)

/-- The two unit laws on cycles for the literal nullary marked-disc count. -/
@[expose] def CountedCycleUnitLaws : Prop :=
  (∀ X Y (a : C.Cycles X Y), C.m.comp X X Y
    (nullaryCycle D P incidence a0 f w hpar C X (hb X)) a - a.val ∈
      LinearMap.range (C.m.differential X Y)) ∧
  ∀ X Y (a : C.Cycles X Y), C.m.comp X Y Y a
    (nullaryCycle D P incidence a0 f w hpar C Y (hb Y)) - a.val ∈
      LinearMap.range (C.m.differential X Y)

/-- Actual counted cycles satisfying the cyclewise laws give cohomological units.
Their representatives, closedness and parity are the already proved native CO count. -/
@[expose] def countedCohomologicalUnits
    (h : CountedCycleUnitLaws D P incidence a0 f w hpar C hb) : C.CohomologicalUnits where
  cycle X := nullaryCycle D P incidence a0 f w hpar C X (hb X)
  even X := nullaryCycle_even D P incidence a0 f w hpar C X (hb X)
  left X Y a := h.1 X Y a
  right X Y a := h.2 X Y a

/-- Normalization of the actual nullary CO class at any cohomological units gives
the two cyclewise laws. This is a class equality for the actual count, not an
independent family of geometric unit-action homotopies. -/
theorem countedCycleUnitLaws_of_unit_normalization (U : C.CohomologicalUnits)
    (hunit : ∀ X, C.cohomologyClass X X
      (nullaryCycle D P incidence a0 f w hpar C X (hb X)) =
        C.cohomologyClass X X (U.cycle X)) :
    CountedCycleUnitLaws D P incidence a0 f w hpar C hb := by
  constructor
  · intro X Y a
    rw [← C.coe_cyclesComp (nullaryCycle D P incidence a0 f w hpar C X (hb X)) a]
    apply (C.cohomologyClass_eq_iff X Y
      (C.cyclesComp X X Y (nullaryCycle D P incidence a0 f w hpar C X (hb X)) a) a).mp
    rw [← C.cohomologyComp_class, hunit]
    simpa only [JainFirst.AInfinityCategory.CohomologicalUnits.unitClass] using
      U.cohomologyComp_unit_left X Y (C.cohomologyClass X Y a)
  · intro X Y a
    rw [← C.coe_cyclesComp a (nullaryCycle D P incidence a0 f w hpar C Y (hb Y))]
    apply (C.cohomologyClass_eq_iff X Y
      (C.cyclesComp X Y Y a (nullaryCycle D P incidence a0 f w hpar C Y (hb Y))) a).mp
    rw [← C.cohomologyComp_class, hunit]
    simpa only [JainFirst.AInfinityCategory.CohomologicalUnits.unitClass] using
      U.cohomologyComp_unit_right X Y (C.cohomologyClass X Y a)

/-- Algebra discharges existence and odd parity of both all-cochain unit-action
homotopies from cyclewise unitality of the actual nullary CO counts. -/
theorem exists_countedUnitActionHomotopies
    (h : CountedCycleUnitLaws D P incidence a0 f w hpar C hb) :
    ∃ κL κR : ∀ X Y, Module.End R (D.Generators X Y →₀ R),
      UnitActionBoundary D P incidence a0 f w hpar C hb κL κR ∧
        ∀ X Y,
          TauCeti.LinearMap.IsHomogeneous (κL X Y)
            ((FloerCountData.cochainQuiver (R := R) D.degree).grading X Y).piece
            ((FloerCountData.cochainQuiver (R := R) D.degree).grading X Y).piece
            (1 : ZMod 2) ∧
          TauCeti.LinearMap.IsHomogeneous (κR X Y)
            ((FloerCountData.cochainQuiver (R := R) D.degree).grading X Y).piece
            ((FloerCountData.cochainQuiver (R := R) D.degree).grading X Y).piece
            (1 : ZMod 2) := by
  let U := countedCohomologicalUnits D P incidence a0 f w hpar C hb h
  refine ⟨leftUnitHomotopy C U, rightUnitHomotopy C U, ⟨?_, ?_⟩, ?_⟩
  · intro X Y a
    exact leftUnitHomotopy_equation C U X Y a
  · intro X Y a
    exact rightUnitHomotopy_equation C U X Y a
  · exact unitHomotopies_odd C U

end JainFirst.PaperFaithful.CO2
