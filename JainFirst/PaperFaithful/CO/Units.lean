module

public import JainFirst.PaperFaithful.CO.Counted
public import JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.AInfinityCohomology
import all JainFirst.FloerCountData

/-!
# Units represented by the actual nullary CO count

CE09 (construction-existence) supplies the two forgetting-unit homotopies. AD08
(adaptation) identifies the quantum unit with the distinguished incidence generator.
The count itself, its closedness and its even parity have already been constructed.
Only the two displayed chain-action identities remain. No strict unit on the chord
complex is assumed. A unit-pair model, if constructed, can subsequently transport
these units to the intrinsic twisted category using `HomotopyUnitFunctorAssembly`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (P : DiscChoices D) {A R : Type} [CommRing R] [CharP R 2]
  (incidence : A → Set M) (a0 : A) (f : IncidenceFinite D P incidence)
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)
  (hpar : CO.CountParity D P incidence f w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree))
  (hb : ∀ X, ClosedOpenBoundary D P incidence f w C X)
  (κL κR : ∀ X Y, Module.End R (D.Generators X Y →₀ R))

/-- CE09, construction-existence: the two actual forgetting-unit action equations. They
hold on all cochains, so they specify chain homotopies rather than just unit laws. -/
def UnitActionBoundary : Prop :=
  (∀ X Y a, C.m.differential X Y (κL X Y a) + κL X Y (C.m.differential X Y a) =
    C.m.comp X X Y (nullaryCycle D P incidence a0 f w hpar C X (hb X)) a - a) ∧
  ∀ X Y a, C.m.differential X Y (κR X Y a) + κR X Y (C.m.differential X Y a) =
    C.m.comp X Y Y a (nullaryCycle D P incidence a0 f w hpar C Y (hb Y)) - a

/-- CE09, construction-existence: the actual CO-unit count represents cohomological
units once the two forgetting-unit boundary identities are proved. -/
def countedUnits (hu : UnitActionBoundary D P incidence a0 f w hpar C hb κL κR) :
    C.CohomologicalUnits where
  cycle X := nullaryCycle D P incidence a0 f w hpar C X (hb X)
  even X := nullaryCycle_even D P incidence a0 f w hpar C X (hb X)
  left X Y a := by
    refine ⟨κL X Y a.val, ?_⟩
    have h := hu.1 X Y a.val
    rw [LinearMap.mem_ker.mp a.property, map_zero, add_zero] at h
    exact h
  right X Y a := by
    refine ⟨κR X Y a.val, ?_⟩
    have h := hu.2 X Y a.val
    rw [LinearMap.mem_ker.mp a.property, map_zero, add_zero] at h
    exact h

/-- AD08 / CE09, adaptation / construction-existence: the quantum-unit normalization
is automatic for these same counted units. It is not an additional unit hypothesis. -/
theorem countedUnits_normalization
    (hu : UnitActionBoundary D P incidence a0 f w hpar C hb κL κR) (X : O) :
    closedOpenZero D P incidence f w hpar C X (hb X) (Finsupp.single a0 1) =
      C.cohomologyClass X X ((countedUnits D P incidence a0 f w hpar C hb κL κR hu).cycle X) :=
  by simp [closedOpenZero, countedUnits]

end JainFirst.PaperFaithful.CO
