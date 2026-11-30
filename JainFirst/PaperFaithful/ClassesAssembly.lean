module

public import JainFirst.PaperFaithful.ClassesComparison
public import JainFirst.PaperFaithful.ClassesFunctor
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.ClassesFunctor
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Assembly from the exact lower CO and pearl interfaces

This is a conditional theorem on actual counted maps, not the requested 37-entry
literature/construction/adaptation classification. All remaining inputs are expanded
in `FixedCountedAcceptances` and `CountedAcceptanceConstruction`. Neither proposition
has a `ResidualGraphPremises` endpoint among its conjuncts.

The native analytic and gluing datum, completed CO, restricted CO/OC, source category,
own-count functor and both pearl comparisons all use this single decorated geometry.
Their characters and scalar extensions are fixed, rather than independent parameters.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
  (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
    (some : V2.Label → Option V2.Label)))
  (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
    (fun _ : Unit ↦ (none : Option V2.Label))))

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K N :=
  Module.compHom N (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- CE07/CE08/CE09 and AD04/AD05/AD06/AD08/AD09/AD10/AD11, OPEN.
These are precisely the lower COC/PSS interfaces on the actual count datum. Native
pearl/PSS/annulus realization and identification with the cited source models remain
required when discharging this proposition. No residual conclusion is assumed here. -/
def FixedCountedAcceptances : Prop :=
  letI := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  letI : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : CountParity S fSource)
    (hboundary : WeightedBoundary S fSource (sourceWeight G q βV βE))
    (hTdegree : CountParity T fTorus)
    (hTboundary : RingWeightedBoundary T fTorus (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR (completedWeight G q βV βE)
      none (some X) (completedPotential q)),
    let C := monotoneCategory S fSource (sourceWeight G q βV βE) hdegree hboundary
    ∃ (pole : Dart E → UnitSphere) (PT : CO.DiscChoices T)
      (fCOT : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hCOTpar : CO.CountParity T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE))
      (hCOTbdy : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE)
        (CO.universalCategory G q βV βE D fTorus hTdegree hTboundary) ()),
      CO.UniversalTorusNormalization G q βV βE D pole fTorus hTdegree hTboundary
        PT fCOT hCOTpar hCOTbdy ∧
      (∀ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
          (w := completedPotential q)).toAInfinity)
        (hobj : ∀ X, F.obj X = ownMixedObjects D fR (completedWeight G q βV βE)
          none some (completedPotential q) hsquare X),
        V4.OwnCountFunctor D fR (completedWeight G q βV βE)
          none some (completedPotential q) hsquare C F hobj →
        CountedComparisonAcceptance S (CO.quantumIncidence pole) ∅
          (sourceWeight G q βV βE) C .torus
          (MatrixFactorization.dgCategoryOver (K := K) (w := completedPotential q)) F
          (CO.completedGraphCOZero G q βV βE D pole fTorus hTdegree hTboundary
            PT fCOT hCOTpar hCOTbdy)) ∧
      ∃ (GPV GFV GPE GFE : ZMod 2 → Type)
        (fPV : ∀ i, Fintype (GPV i)) (fFV : ∀ i, Fintype (GFV i))
        (fPE : ∀ i, Fintype (GPE i)) (fFE : ∀ i, Fintype (GFE i)),
        letI := fPV
        letI := fFV
        letI := fPE
        letI := fFE
        Pearl.CountedLocalModels
          (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
          C (sourceWeight G q βV βE)
          (vertexWeights G hc q) (vertexWeights_inverse_sum G hc q hq)
          (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))

/-- AD02/AD04/AD05/AD06/AD08/AD09/AD10/AD11, adaptation. All residual endpoints
are derived from actual gluing, normalized actual CO, Smith-C transfer, counted Cardy
and unit identities, the same-functor pearl square, and counted local PSS acceptance. -/
theorem residualGraphPremises_of_countedAcceptances
    (hA : AnalyticPremises G D) (hg : NativeGluingPremises G hc D)
    (h : FixedCountedAcceptances G hc q hq βV βE D fG fR fSource fTorus) :
    ResidualGraphPremises G hc q hq βV βE D fG fR fSource fTorus := by
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨hpar, hdegree, hboundary, hTdegree, hTboundary, hsquare, hpositive⟩ :=
    nativeCountConclusions_of_gluing G hc q hq βV βE D fG fR fSource fTorus hA hg
  let C := monotoneCategory S fSource (sourceWeight G q βV βE) hdegree hboundary
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare,
    GPV, GFV, GPE, GFE, fPV, fFV, fPE, fFE, hlocal⟩ :=
    h hdegree hboundary hTdegree hTboundary hsquare
  let := fPV
  let := fFV
  let := fPE
  let := fFE
  have hTnonzero := CO.universalTorusSelfNonzero_of_Koszul_normalization
    G q βV βE D pole fTorus hTdegree hTboundary PT fCOT hCOTpar hCOTbdy hnorm
  have hcompleted := CO.completedGraphCOZero_bijective_of_Koszul_normalization
    G q βV βE D pole fTorus hTdegree hTboundary PT fCOT hCOTpar hCOTbdy hnorm
  refine ⟨hpar, hdegree, hboundary, hTdegree, hTboundary, hTnonzero,
    hsquare, hpositive, ?_, ?_⟩
  · intro F hobj hcounts
    exact comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅
      (sourceWeight G q βV βE) C .torus
      (MatrixFactorization.dgCategoryOver (K := K) (w := completedPotential q)) F
      (CO.completedGraphCOZero G q βV βE D pole fTorus hTdegree hTboundary
        PT fCOT hCOTpar hCOTbdy) hcompleted.injective (hcompare F hobj hcounts)
  · exact Pearl.graphLocalPearlModels_of_countedLocalModels C (sourceWeight G q βV βE)
      G hc q hq hlocal

/-- CE01--CE09/AD01--AD11, OPEN conditional construction on the inhabited graph domain.
Its remaining properties are lower counted-map acceptances, never residual endpoints.
The native/source-model obligations not encoded by these lower interfaces are recorded
in the M9c audit; this is not the requested three-class `ConstructionExistence`. -/
def CountedAcceptanceConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label)))
      (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D ∧
        FixedCountedAcceptances i.graph i.cubic i.weight i.vertexWeights
          i.vertexLift i.edgeLift D fG fR fSource fTorus

omit [Fintype V] [Fintype E] in
/-- CE01--CE06, construction-existence. The counted acceptance construction supplies
the same native analytic/gluing witnesses; no independent datum is chosen. -/
theorem nativeConstructionExistence_of_countedAcceptances
    (h : CountedAcceptanceConstruction) : NativeConstructionExistence := by
  intro i
  obtain ⟨D, fG, fR, fSource, fTorus, hA, hg, _⟩ := h i
  exact ⟨D, fG, fR, fSource, fTorus, hA, hg⟩

omit [Fintype V] [Fintype E] in
/-- DS04/DS08, adaptation, discharged conditionally on actual construction. The
constructed count and same-functor domains have an actual theta-input instance. -/
theorem exists_constructedOwnCountFunctor (h : CountedAcceptanceConstruction) :
    ∃ (i : ClassesInput)
      (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D ∧
        NativeOwnFunctorExists i.graph i.weight i.vertexLift i.edgeLift
          D fG fR fSource := by
  obtain ⟨i, D, fG, fR, fSource, fTorus, hA, hg, hcounts⟩ :=
    exists_nativeCountConclusions (nativeConstructionExistence_of_countedAcceptances h)
  exact ⟨i, D, fG, fR, fSource, hA, hg,
    nativeOwnFunctorExists_of_countConclusions i.graph i.weight i.vertexLift i.edgeLift
      D fG fR fSource fTorus hcounts⟩

omit [Fintype V] [Fintype E] in
/-- CE01--CE09/AD02/AD04--AD11, conditional construction/adaptation. The unchanged
residual count construction follows from the exact lower COC/PSS interfaces. -/
theorem residualCountConstruction_of_countedAcceptances
    (h : CountedAcceptanceConstruction) : ResidualCountConstruction := by
  intro V E fV fE neE G hlo hc q he hq βV βE
  let i : ClassesInput := {
    Vertex := V
    Edge := E
    vertexFintype := fV
    edgeFintype := fE
    edgeNonempty := neE
    graph := G
    loopless := hlo
    cubic := hc
    weight := q
    edgeWeights := he
    vertexWeights := hq
    vertexLift := βV
    edgeLift := βE }
  obtain ⟨D, fG, fR, fSource, fTorus, hA, hg, hcounts⟩ := h i
  exact ⟨D, fG, fR, fSource, fTorus, hA,
    residualGraphPremises_of_countedAcceptances G hc q hq βV βE
      D fG fR fSource fTorus hA hg hcounts⟩

omit [Fintype V] [Fintype E] in
/-- CE01--CE09/AD02/AD04--AD11, conditional construction/adaptation. The original Jain
target follows without assuming any residual generation, mirror-map or local-model field. -/
theorem jainFirstConjecture_of_countedAcceptances
    (h : CountedAcceptanceConstruction) : JainFirstConjecture.{u, v} :=
  jainFirstConjecture_of_residualCountConstruction
    (residualCountConstruction_of_countedAcceptances h)

end JainFirst.PaperFaithful
