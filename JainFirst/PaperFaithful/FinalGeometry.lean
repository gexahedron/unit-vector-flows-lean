module

public import JainFirst.PaperFaithful.RootAssembly
public import JainFirst.PaperFaithful.RootSelectedDomain
public import JainFirst.PaperFaithful.FinalNative
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.ClassesDomains

/-!
# Separating ordinary construction from the product-data adaptations

CE01--CE06 supply the actual geometry, finite chord enumerations, analytic operators,
regularity, index formula, and full-building compactification acceptances. AD01
supplies coherence, the four fixed product boundary structures and the disjoint-pair
Hamiltonian convention. These were mixed in `CompactifiedConstructionExistence`.
This file separates them and proves the adapter back to that exact proposition.

The analytic predicates remain the literal V4 predicates. Full native Sobolev and
all-index realization are not inferred from them. No native analysis is performed.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- N01/N02, CE01/CE02: ordinary geometric and analytic construction data.
No regularity, compactness, coherence, or count identity is a structure field. -/
structure FinalGeometryData (i : ClassesInput) where
  /-- N01: the actual decorated polygon geometry. -/
  geometry : FloerGeometry (form := sphereProductForm (Dart i.Edge))
    (V2.decoratedLabels i.graph)
  /-- N01: the actual finite chord enumerations. -/
  generators : ∀ X Y, Fintype (geometry.Generators X Y)
  /-- N02: the analytic operators on the decorated geometry. -/
  analytic : V4.AnalyticData geometry
  /-- N02: the operators on the literal source pullback. -/
  sourceAnalytic : V4.AnalyticData (V2.pullbackGeometry geometry
    (some : V2.Label → Option V2.Label))
  /-- N02: the operators on the literal universal pullback. -/
  torusAnalytic : V4.AnalyticData (V2.pullbackGeometry geometry
    (fun _ : Unit ↦ (none : Option V2.Label)))

/-- N02/N03/N04/N08/N09/N10, CE02--CE06: realized analytic operators,
regularity, index grading and the three full-building compactifications. The latter
retain extraction, cross-class finiteness and exhaustive faces. The stronger native
Sobolev/collar construction remains part of realizing these data, not a proved fact. -/
def FinalGeometryConstructed (i : ClassesInput) (d : FinalGeometryData i) : Prop :=
  V4.AnalyticRealization d.geometry d.analytic ∧
  V4.Regularity d.geometry d.analytic ∧ V4.IndexGrading d.geometry d.analytic ∧
  V4.AnalyticRealization _ d.sourceAnalytic ∧ V4.Regularity _ d.sourceAnalytic ∧
  V4.IndexGrading _ d.sourceAnalytic ∧
  V4.AnalyticRealization _ d.torusAnalytic ∧ V4.Regularity _ d.torusAnalytic ∧
  V4.IndexGrading _ d.torusAnalytic ∧
  ∃ hn : GraphNativeCompactifications i.graph i.cubic d.geometry,
    FinalNativeAnalysis d.geometry
      (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (decoratedMaslov i.graph i.cubic) hn.1 ∧
    FinalNativeAnalysis
      (V2.pullbackGeometry d.geometry (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (pullbackSourceMaslov i.graph i.cubic) hn.2.1 ∧
    FinalNativeAnalysis
      (V2.pullbackGeometry d.geometry (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (fun _ ↦ decoratedMaslov i.graph i.cubic none) hn.2.2

/-- N05/N06/N07, AD01/CE01: coherence, four fixed product-J boundary equations,
and the exact disjoint-pair Hamiltonian convention, all on the same geometry. -/
def FinalGeometryAdaptation (i : ClassesInput) (d : FinalGeometryData i) : Prop :=
  V4.PerturbationCoherence d.geometry ∧
  V4.BoundaryStructureAt d.geometry (some .vertex)
    (V4.potentialProductStructure (Dart i.Edge)) ∧
  V4.BoundaryStructureAt d.geometry (some .edge)
    (V4.potentialProductStructure (Dart i.Edge)) ∧
  V4.BoundaryStructureAt d.geometry (some .torus)
    (V4.potentialProductStructure (Dart i.Edge)) ∧
  V4.BoundaryStructureAt d.geometry none (V4.potentialProductStructure (Dart i.Edge)) ∧
  V4.DisjointPairHamiltonian i.graph d.geometry ∧
  FinalNativeCoherence d.geometry (fun _ ↦ V4.potentialProductStructure (Dart i.Edge)) ∧
  FinalNativeCoherence
    (V2.pullbackGeometry d.geometry (some : V2.Label → Option V2.Label))
    (fun _ ↦ V4.potentialProductStructure (Dart i.Edge)) ∧
  FinalNativeCoherence
    (V2.pullbackGeometry d.geometry (fun _ : Unit ↦ (none : Option V2.Label)))
    (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))

/-- N01--N04/N08--N10, CE01--CE06: existence on every actual graph input.
No adaptation equation or source assertion is included in this proposition. -/
def FinalGeometryExistence : Prop :=
  ∀ i : ClassesInput, ∃ d : FinalGeometryData i, FinalGeometryConstructed i d

/-- CE01: the geometry datum fixed by ordinary construction, before adaptations. -/
def finalGeometryData (hc : FinalGeometryExistence) (i : ClassesInput) :
    FinalGeometryData i := Classical.choose (hc i)

/-- CE02--CE06: the construction clauses for the exact selected datum. -/
theorem finalGeometryData_constructed (hc : FinalGeometryExistence) (i : ClassesInput) :
    FinalGeometryConstructed i (finalGeometryData hc i) := Classical.choose_spec (hc i)

/-- AD01: ordinary adaptations on the selected construction data only. -/
def FinalOrdinaryAdaptation (hc : FinalGeometryExistence) : Prop :=
  ∀ i, FinalGeometryAdaptation i (finalGeometryData hc i)

/-- CE01--CE06/AD01: construction and the separately stated ordinary equations
give the exact old compactified construction. No positive-count equation is assumed. -/
theorem compactifiedConstruction_of_finalGeometry (hc : FinalGeometryExistence)
    (ha : FinalOrdinaryAdaptation hc) : CompactifiedConstructionExistence := by
  intro i
  let d := finalGeometryData hc i
  rcases finalGeometryData_constructed hc i with
    ⟨hr, hreg, hind, hrs, hregs, hinds, hrt, hregt, hindt, hn, _hnative⟩
  rcases ha i with ⟨hcoh, hJV, hJE, hJT, hJU, hzero, _hcoherent⟩
  exact ⟨d.geometry, d.generators,
    ⟨d.analytic, d.sourceAnalytic, d.torusAnalytic, hcoh,
      hr, hreg, hind, hrs, hregs, hinds, hrt, hregt, hindt,
      hJV, hJE, hJT, hJU, hzero⟩, hn⟩

/-- DS08: the input domain is inhabited independently of all final premises.
The witness is the existing theta graph with compatible weights and both lifts. -/
theorem finalInput_nonempty : Nonempty ClassesInput := classesInput_nonempty

end JainFirst.PaperFaithful
