module

public import JainFirst.PaperFaithful.FinalComparison
public import JainFirst.PaperFaithful.FinalLocal
public import JainFirst.PaperFaithful.RootNormalization
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesFunctor
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.RootNormalization
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The final fixed-graph construction and its separate assertion classes

The graph data fix every raw count presentation and every source map before an
adaptation equation is asserted. Construction supplies finiteness. The cited
source maps and the adaptation equations then assemble the old exact lower
acceptance. This file contains no native analysis and no new generation argument.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (fR : PositiveRigidFiniteness D)
  (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
    (fun _ : Unit ↦ (none : Option V2.Label))))

variable [fG : ∀ X Y, Fintype (D.Generators X Y)]

local notation "S" => CO.sourceGeometry G D
local notation "T" => CO.universalGeometry G D
local notation "Rhat" => Completion (criticalRoots q)

local instance finalSourceGenerators : ∀ X Y : V2.Label,
    Fintype ((CO.sourceGeometry G D).Generators X Y) :=
  fun X Y ↦ fG (some X) (some Y)
local instance finalUniversalGenerators : ∀ X Y : Unit,
    Fintype ((CO.universalGeometry G D).Generators X Y) := fun _ _ ↦ fG none none

variable
  (sourceCharacter : PolygonClass (TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G ∘ some) →+ Additive Kˣ)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K)
    (CO.sourceGeometry G D).degree))
  (hTdegree : CountParity (CO.universalGeometry G D) fTorus)
  (hTboundary : RingWeightedBoundary (CO.universalGeometry G D) fTorus
    (CO.universalWeight G q βV βE))
  (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR (completedWeight G q βV βE)
    none (some X) (completedPotential q))

local notation "CT" => CO.universalCategory G q βV βE D fTorus hTdegree hTboundary
local notation "MFCategory" =>
  MatrixFactorization.dgCategoryOver (K := K) (w := completedPotential q)
local notation "QB" => (MatrixFactorization.dgQuiver (completedPotential q)).restrictScalars
  (K := K)
local notation "ownT" => ownMixedObjects D fR (completedWeight G q βV βE)
  none some (completedPotential q) hsquare V2.Label.torus
local notation "qV" => vertexWeights G hc q
local notation "hqV" => vertexWeights_inverse_sum G hc q hq
local notation "qE" =>
  (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))

local instance (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)
local instance (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- CE07--CE09/C30/T01/T07/T12/T15: specified graph construction data.
A dependent tuple avoids compiling a constructor across opaque proof predicates;
all components are mathematical data and none is an acceptance theorem. -/
@[expose] def FinalGraphData
    (_sourceCharacter : PolygonClass (TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G ∘ some) →+ Additive Kˣ) :=
  Σ pole : Dart E → UnitSphere,
  Σ PT : CO.DiscChoices T,
  Σ _model : PeriodicTotal (completedTorusComplex (criticalRoots q)
    (koszulComplex (Dart E) (fun i ↦ (q i : K)))) ≃ₗ[Rhat]
    (FloerCountData.cochainQuiver (R := Rhat) (T).degree).hom () (),
  Σ _local : FinalLocalData (Λ := PolygonClass (TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G ∘ some)) C qV hqV qE,
  Σ _special : SpecialPearlData K Rhat (Fintype.card (Dart E))
    ((S).Generators .torus .torus →₀ K) ((QB).hom ownT ownT),
  Σ _smith : FinalSmithSourceData K,
    ∀ (fCOT : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hpar : CO.CountParity T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE))
      (hb : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE) CT ())
      (F : (C).ParityFunctor (MFCategory).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects D fR (completedWeight G q βV βE)
        none some (completedPotential q) hsquare X)
      (_hcounts : V4.OwnCountFunctor D fR (completedWeight G q βV βE)
        none some (completedPotential q) hsquare C F hobj),
    FinalComparisonData (k := K) (R := Rhat)
      (Qhat := (CT).HomCohomology () ()) S C .torus MFCategory F
      (CO2.countedHochschildSquare S .torus C) (Fintype.card (Dart E))
      (CO.completedGraphCOZero G q βV βE D pole fTorus hTdegree hTboundary
        PT fCOT hpar hb)

variable (d : FinalGraphData G hc q hq βV βE D fR fTorus
  C hTdegree hTboundary hsquare sourceCharacter)

/-- C01/CE07: the incidence poles fixed by construction. -/
abbrev FinalGraphData.pole := d.1

/-- C01/CE07: the universal marked-disc choices fixed by construction. -/
abbrev FinalGraphData.PT := d.2.1

/-- C06/AD08: the chain-model candidate fixed before its count equations. -/
abbrev FinalGraphData.torusModel := d.2.2.1

/-- T01/T07/T12/T15, CE04: the same-category local/source PSS data. -/
abbrev FinalGraphData.localData := d.2.2.2.1

/-- C30/S02, CE04/AD11: the single before-functor special source datum. -/
abbrev FinalGraphData.special := d.2.2.2.2.1

/-- S01/AD09: the single before-functor source CO datum. -/
abbrev FinalGraphData.smith := d.2.2.2.2.2.1

/-- CE07--CE09: counted comparison data for the same actual functor. -/
abbrev FinalGraphData.comparison := d.2.2.2.2.2.2

local notation "comparisonData" => FinalGraphData.comparison G hc q hq βV βE D fR
  fTorus sourceCharacter C hTdegree hTboundary hsquare d

/-- C02/C10/C16/C30/T02/T04/T12/T14/T16, CE04--CE09: construction
acceptances on these fixed graph data. The special mixed curvature is exactly the
completed potential minus the critical value zero. No source assertion occurs here. -/
def FinalGraphConstructed : Prop :=
  ∃ fCOT : CO.IncidenceFinite T d.PT (CO.quantumIncidence d.pole),
    FinalLocalConstructed C qV hqV qE d.localData ∧
    ∀ hpar hb F hobj hcounts,
      (comparisonData fCOT hpar hb F hobj hcounts).source = d.smith ∧
      (comparisonData fCOT hpar hb F hobj hcounts).special =
        castSpecialPearlTarget QB (hobj .torus).symm d.special ∧
      FinalComparisonConstructed S (CO.quantumIncidence d.pole) C .torus MFCategory F
        (CO.completedGraphCOZero G q βV βE D d.pole fTorus hTdegree hTboundary
          d.PT fCOT hpar hb)
        (CO2.countedHochschildSquare S .torus C) (Fintype.card (Dart E))
        (comparisonData fCOT hpar hb F hobj hcounts) (completedPotential q) 0

/-- CE07/C02: the exact finite universal marked fibres fixed by construction. -/
theorem finalGraphFinite (h : FinalGraphConstructed G hc q hq βV βE D fR
    fTorus sourceCharacter C hTdegree hTboundary hsquare d) :
    CO.IncidenceFinite T d.PT (CO.quantumIncidence d.pole) := Classical.choose h

/-- CE04--CE09: the remaining exact construction clauses on the selected data. -/
theorem finalGraph_constructed
    (h : FinalGraphConstructed G hc q hq βV βE D fR fTorus
      sourceCharacter C hTdegree hTboundary hsquare d) :
    FinalLocalConstructed C qV hqV qE d.localData ∧
    ∀ hpar hb F hobj hcounts,
      (comparisonData (finalGraphFinite G hc q hq βV βE D fR fTorus
        sourceCharacter C hTdegree hTboundary hsquare d h) hpar hb F hobj hcounts).source =
        d.smith ∧
      (comparisonData (finalGraphFinite G hc q hq βV βE D fR fTorus
        sourceCharacter C hTdegree hTboundary hsquare d h) hpar hb F hobj hcounts).special =
        castSpecialPearlTarget QB (hobj .torus).symm d.special ∧
      FinalComparisonConstructed S (CO.quantumIncidence d.pole) C .torus MFCategory F
        (CO.completedGraphCOZero G q βV βE D d.pole fTorus hTdegree hTboundary
          d.PT (finalGraphFinite G hc q hq βV βE D fR fTorus
            sourceCharacter C hTdegree hTboundary hsquare d h) hpar hb)
        (CO2.countedHochschildSquare S .torus C) (Fintype.card (Dart E))
        (comparisonData _ hpar hb F hobj hcounts) (completedPotential q) 0 :=
  Classical.choose_spec h

variable (h : FinalGraphConstructed G hc q hq βV βE D fR fTorus
  sourceCharacter C hTdegree hTboundary hsquare d)

local notation "fCOT" => finalGraphFinite G hc q hq βV βE D fR fTorus
  sourceCharacter C hTdegree hTboundary hsquare d h
local notation "hconstructed" => finalGraph_constructed G hc q hq βV βE D fR
  fTorus sourceCharacter C hTdegree hTboundary hsquare d h
local notation "completed" => CO.completedGraphCOZero G q βV βE D d.pole fTorus
  hTdegree hTboundary d.PT fCOT

/-- C30/AD11: every same-count functor presentation uses the SAME special source
map and SAME pearl/chord map selected before the functor. Only the target object
equality is transported. In particular AD11 cannot set its source map to `F₁` or
choose a fresh identity comparison in order to encode the desired conclusion. -/
theorem finalGraph_special_source_fixed :
    ∀ hpar hb F hobj hcounts,
      (comparisonData fCOT hpar hb F hobj hcounts).special.phi = d.special.phi ∧
      (comparisonData fCOT hpar hb F hobj hcounts).special.p = d.special.p := by
  intro hpar hb F hobj hcounts
  rw [((hconstructed).2 hpar hb F hobj hcounts).2.1]
  exact ⟨castSpecialPearlTarget_phi QB (hobj .torus).symm d.special,
    castSpecialPearlTarget_p QB (hobj .torus).symm d.special⟩

/-- S01/AD09: the cited Smith source carriers and both source CO maps are fixed
before the native functor. In particular they cannot be chosen from a desired
native injectivity conclusion by altering the source for each functor presentation. -/
theorem finalGraph_smith_source_fixed :
    ∀ hpar hb F hobj hcounts,
      (comparisonData fCOT hpar hb F hobj hcounts).source = d.smith :=
  fun hpar hb F hobj hcounts ↦ ((hconstructed).2 hpar hb F hobj hcounts).1

/-- LI06/LI07/S01/S02/S04: the cited assertions on the exact fixed source
data. Theorems C and 7.2 are source statements; their native comparison squares
and the curved/character adaptations are independent open obligations. -/
def FinalGraphCited : Prop :=
  FinalLocalSourceAssertions C qV hqV qE d.localData (hconstructed).1 ∧
  ∀ hpar hb F hobj hcounts,
    let c := comparisonData fCOT hpar hb F hobj hcounts
    FinalSmithCAssertion S C .torus MFCategory F (completed hpar hb)
      (CO2.countedHochschildSquare S .torus C) (Fintype.card (Dart E)) c ∧
    FinalSpecialAssertion S (CO.quantumIncidence d.pole) C .torus MFCategory F
      (completed hpar hb) (CO2.countedHochschildSquare S .torus C)
      (Fintype.card (Dart E)) c (completedPotential q) 0
      ((hconstructed).2 hpar hb F hobj hcounts).2.2

/-- C03/C04/C06/C35 and AD08: the exact chain-model and incidence-basis count
comparison, not completed-CO injectivity. The canonical algebra fills the other
old normalization fields by `universalTorusNormalization_of_incidence_comparison`. -/
def FinalUniversalNormalization
    (hpar : CO.CountParity T d.PT (CO.quantumIncidence d.pole) fCOT
      (CO.universalWeight G q βV βE))
    (hb : CO.ClosedOpenBoundary T d.PT (CO.quantumIncidence d.pole) fCOT
      (CO.universalWeight G q βV βE) CT ()) : Prop :=
  ∃ hmodel : d.torusModel.toLinearMap ∘ₗ periodicTotalDifferential
      (completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) (fun i ↦ (q i : K)))) =
        (CT).m.differential () () ∘ₗ d.torusModel.toLinearMap,
    ∀ a : CO.QuantumCell (Dart E),
      (CO.koszulTarget (fun i ↦ (q i : K)) (criticalRoots q) (criticalRoots_sq q)
        ((CT).m.differential () ()) ((CT).differential_sq () ()) d.torusModel hmodel).symm
          (completed hpar hb (Finsupp.single a 1)) =
        CO2.completedIncidenceEquiv (fun i ↦ (q i : K)) (criticalRoots q)
          (criticalRoots_sq q) (Finsupp.single a 1)

/-- AD03--AD11: every remaining adaptation on the selected graph construction.
This is a conjunction of the universal chain/count normalization, actual counted
comparison equations, and local class-refined/PSS equations. No residual endpoint
or unrestricted special-square existential is a conjunct. -/
def FinalGraphAdaptation : Prop :=
  ∃ (hpar : CO.CountParity T d.PT (CO.quantumIncidence d.pole) fCOT
      (CO.universalWeight G q βV βE))
    (hb : CO.ClosedOpenBoundary T d.PT (CO.quantumIncidence d.pole) fCOT
      (CO.universalWeight G q βV βE) CT ()),
    FinalUniversalNormalization G hc q hq βV βE D fR fTorus
      sourceCharacter C hTdegree hTboundary hsquare d h hpar hb ∧
    (∀ F hobj hcounts,
      FinalComparisonAdaptation S (CO.quantumIncidence d.pole) ∅ sourceCharacter
        C .torus MFCategory F
        (completed hpar hb) (CO2.countedHochschildSquare S .torus C)
        (Fintype.card (Dart E)) (comparisonData fCOT hpar hb F hobj hcounts)
        (completedPotential q) 0 ((hconstructed).2 hpar hb F hobj hcounts).2.2
        (finalIncidencePairing K (Dart E))) ∧
    FinalLocalAdaptation C sourceCharacter qV hqV qE d.localData (hconstructed).1

/-- CE04--CE09/AD03--AD11: wiring the separated fields proves the exact old
fixed acceptance. The only special-square existential is manufactured as a proved
output from the fixed special model, the source assertion and its naturality equation. -/
theorem fixedCountedAcceptances_of_finalGraph
    (hlit : FinalGraphCited G hc q hq βV βE D fR fTorus
      sourceCharacter C hTdegree hTboundary hsquare d h)
    (ha : FinalGraphAdaptation G hc q hq βV βE D fR fTorus
      sourceCharacter C hTdegree hTboundary hsquare d h) :
    ∃ (pole : Dart E → UnitSphere) (PT : CO.DiscChoices T)
      (f : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hp : CO.CountParity T PT (CO.quantumIncidence pole) f (CO.universalWeight G q βV βE))
      (hb : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) f
        (CO.universalWeight G q βV βE) CT ()),
      CO.UniversalTorusNormalization G q βV βE D pole fTorus hTdegree hTboundary
        PT f hp hb ∧
      (∀ F hobj, V4.OwnCountFunctor D fR (completedWeight G q βV βE)
        none some (completedPotential q) hsquare C F hobj →
        CountedComparisonAcceptance S (CO.quantumIncidence pole) ∅ sourceCharacter
          C .torus MFCategory F
          (CO.completedGraphCOZero G q βV βE D pole fTorus hTdegree hTboundary
            PT f hp hb)) ∧
      ∃ (GPV GFV GPE GFE : ZMod 2 → Type)
        (fPV : ∀ i, Fintype (GPV i)) (fFV : ∀ i, Fintype (GFV i))
        (fPE : ∀ i, Fintype (GPE i)) (fFE : ∀ i, Fintype (GFE i)),
        letI := fPV; letI := fFV; letI := fPE; letI := fFE
        Pearl.CountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
          C sourceCharacter qV hqV qE := by
  rcases ha with ⟨hpar, hb, ⟨hmodel, hsame⟩, hcompare, hlocal⟩
  refine ⟨d.pole, d.PT, fCOT, hpar, hb,
    universalTorusNormalization_of_incidence_comparison G q βV βE D d.pole
      fTorus hTdegree hTboundary d.PT fCOT hpar hb d.torusModel hmodel hsame, ?_, ?_⟩
  · intro F hobj hcounts
    exact countedComparisonAcceptance_of_final S (CO.quantumIncidence d.pole) ∅ sourceCharacter
      C .torus MFCategory F (completed hpar hb) (CO2.countedHochschildSquare S .torus C)
      (Fintype.card (Dart E)) (comparisonData fCOT hpar hb F hobj hcounts)
      (completedPotential q) 0 ((hconstructed).2 hpar hb F hobj hcounts).2.2
      (finalIncidencePairing K (Dart E)) (hlit.2 hpar hb F hobj hcounts)
      (hcompare F hobj hcounts)
  · exact ⟨_, _, _, _, d.localData.fPV, d.localData.fFV, d.localData.fPE, d.localData.fFE,
      countedLocalModels_of_final C sourceCharacter qV hqV qE d.localData
        (hconstructed).1 hlit.1 hlocal⟩

end JainFirst.PaperFaithful
