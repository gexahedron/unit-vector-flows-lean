module

public import JainFirst.PaperFaithful.CO2.CountedUnits
public import JainFirst.PaperFaithful.CO.Fields
import all JainFirst.PaperFaithful.CO2.CountedUnits
import all JainFirst.PaperFaithful.CO.Fields
import all JainFirst.PaperFaithful.CO.Units

/-!
# Cyclewise counted units supply the lower unit-action witnesses

CO2 constructs odd all-cochain action primitives from cyclewise unit laws of the
actual nullary CO count. The old root's counted units have exactly those same cycles;
only their proof fields differ. This adapter proves their equality, including inside
the dependent e-plus/f and mixed-functor clauses of the old acceptance.

Native realization and the cyclewise laws remain CE07/CE09. Separate geometric
construction of arbitrary all-cochain primitives is not needed merely to discharge
the old lower existential. No functor-unit-preservation conclusion is an input.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (P : CO.DiscChoices D) {A k : Type} [Field k] [CharP k 2]
  (incidence : A → Set M) (a0 : A) (fCO : CO.IncidenceFinite D P incidence)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hpar : CO.CountParity D P incidence fCO w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree))
  (hb : ∀ X, CO.ClosedOpenBoundary D P incidence fCO w C X)
  (hcycle : CO2.CountedCycleUnitLaws D P incidence a0 fCO w hpar C hb)

/-- CE09: old and new counted units are equal as unit data, since their cycles and
parities are the same actual nullary CO counts and the remaining fields are proofs.
Thus dependent strict-model clauses can use the constructed cyclewise units directly. -/
theorem sourceCountedUnits_eq_cycleUnits
    (κL κR : ∀ X Y, Module.End k (D.Generators X Y →₀ k))
    (hu : CO.UnitActionBoundary D P incidence a0 fCO w hpar C hb κL κR) :
    CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu =
      CO2.countedCohomologicalUnits D P incidence a0 fCO w hpar C hb hcycle := rfl

/-- CE09: construct both lower all-cochain primitives with the EXACT counted unit
data used by the old root. Only the cyclewise unit laws for the actual count remain
open. Their source/native realization is not replaced by this algebraic construction. -/
theorem exists_sourceCountedUnits_of_cycleLaws :
    ∃ (κL κR : ∀ X Y, Module.End k (D.Generators X Y →₀ k))
      (hu : CO.UnitActionBoundary D P incidence a0 fCO w hpar C hb κL κR),
      CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu =
        CO2.countedCohomologicalUnits D P incidence a0 fCO w hpar C hb hcycle := by
  obtain ⟨κL, κR, hu, _⟩ :=
    CO2.exists_countedUnitActionHomotopies D P incidence a0 fCO w hpar C hb hcycle
  exact ⟨κL, κR, hu, sourceCountedUnits_eq_cycleUnits D P incidence a0 fCO w hpar C hb
    hcycle κL κR hu⟩

end JainFirst.PaperFaithful
