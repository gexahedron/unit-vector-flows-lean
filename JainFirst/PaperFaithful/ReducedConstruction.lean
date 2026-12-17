module

public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.PaperFaithful.LocalSteps
public import JainFirst.PaperFaithful.TorusPotentials
public import JainFirst.PaperFaithful.LocalModels
public import JainFirst.PaperFaithful.OpenReduction
public import JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V3.Cards.NormalizationCoordinates

/-!
# Removing proved obligations from the old count-level root

This is a smaller, explicitly OPEN count-level implication. Coefficient existence,
all four boundary disc-potential clauses, and the actual own-count functor are proved.
The final comparison still asks for generation in the intrinsic envelope and bijectivity
of the actual torus map. It is consequently not a replacement for the missing Route G
statement audit: no counted closed--open map is defined by this file.

The native analytic interface was still being written when this file was started.
The analytic propositions below retain V4's literal operators and equations; their
mapping to the new interface is recorded in `statement_audit.md`.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Native analytic existence for the same three literal pullbacks. The boundary
structures used for the potential calculation are the product complex structures. -/
def AnalyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  ∃ (A : V4.AnalyticData D) (AS : V4.AnalyticData S) (AT : V4.AnalyticData T),
    V4.PerturbationCoherence D ∧
    V4.AnalyticRealization D A ∧ V4.Regularity D A ∧ V4.IndexGrading D A ∧
    V4.AnalyticRealization S AS ∧ V4.Regularity S AS ∧ V4.IndexGrading S AS ∧
    V4.AnalyticRealization T AT ∧ V4.Regularity T AT ∧ V4.IndexGrading T AT ∧
    V4.BoundaryStructureAt D (some .vertex) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D (some .edge) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D (some .torus) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)) ∧
    V4.DisjointPairHamiltonian G D

/-- The remaining count identities and comparisons, with every coefficient fixed by
`Coefficients.lean`. Generation and the torus-map comparison remain open endpoint inputs;
they must still be replaced by statements on actual counted CO/OC maps for action 3. -/
def ResidualGraphPremises (hc : G.Cubic) (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))) : Prop :=
  letI := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  letI : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  CountParity D fR ∧
  ∃ (hdegree : CountParity S fSource)
    (hboundary : WeightedBoundary S fSource (sourceWeight G q βV βE)),
  let C := monotoneCategory S fSource (sourceWeight G q βV βE) hdegree hboundary
  let wR := completedWeight G q βV βE
  let wT := wR.comp (pullbackClassMap (L := V2.decoratedLabels G)
    (fun _ : Unit ↦ (none : Option V2.Label)))
  ∃ (hTdegree : CountParity T fTorus) (hTboundary : RingWeightedBoundary T fTorus wT),
    Nontrivial ((ringMonotoneCategory T fTorus wT hTdegree hTboundary).HomCohomology () ()) ∧
  ∃ hsquare : ∀ X : V2.Label,
      MixedScalarSquare D fR wR none (some X) (completedPotential q),
    V4.MixedPositiveStasheff D fR wR none some ∧
    (∀ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := completedPotential q)).toAInfinity)
      (hobj : ∀ X, F.obj X =
        ownMixedObjects D fR wR none some (completedPotential q) hsquare X),
      V4.OwnCountFunctor D fR wR none some (completedPotential q) hsquare C F hobj →
      ∃ (U : (twistedCategory C).CohomologicalUnits)
        (W : (twistedCategory (MatrixFactorization.dgCategoryOver (K := K)
          (w := completedPotential q)).toAInfinity).CohomologicalUnits),
        V4.UnitPreservingHomotopy _ _ (twistedFunctor C _ F) U W ∧
        TorusSplitGenerates C U .torus ∧
        Function.Bijective (F.cohomologyMap .torus .torus)) ∧
    GraphLocalPearlModels G hc q hq C

/-- The smaller OPEN simultaneous construction. This is intentionally not called
`CitedAssertions`: the last two comparison clauses are not yet a statement of Route G. -/
def ResidualCountConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → ∀ hc : G.Cubic, ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    ∀ hq : (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0),
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label)))
      (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      AnalyticPremises G D ∧ ResidualGraphPremises G hc q hq
        βV βE D fG fR fSource fTorus

/-- Coefficients, all disc potentials and the own-count functor no longer need to
be assumed in order to supply the old V4 root. The residual endpoint inputs stay explicit. -/
theorem countLevelConstruction_of_residual (h : ResidualCountConstruction) :
    V4.CountLevelConstruction := by
  intro V E _ _ _ G hlo hc q he hv βV βE
  obtain ⟨D, fG, fR, fSource, fTorus, hA, hD⟩ := h G hlo hc q he hv βV βE
  obtain ⟨A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, hJV, hJE, hJT, hJU, hzero⟩ := hA
  obtain ⟨hparity, hdegree, hboundary, hTdegree, hTboundary,
    hTnonzero, hsquare, hpositive, hcompare, hlocal⟩ := hD
  obtain ⟨hω, hν, hperiod, hU, hcritical, hbase, hpinned⟩ :=
    coefficient_normalization G q βV βE
  let φ := incidentEnumeration G hc
  have hpot := graph_vertexEdgePotentials_zero G φ q βV βE D hJV hJE hv
  obtain ⟨hcriticalPotential, hpotential⟩ := torus_potentials_product G q βV βE D hJT hJU
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let C := monotoneCategory S fSource (sourceWeight G q βV βE) hdegree hboundary
  have hself := sourceSelfNonzero_of_graphLocalPearlModels G hc q hv C hlocal
  obtain ⟨F, hobj, hcounts⟩ := V4.exists_ownCountFunctor_of_rootWeights G q βV βE
    (criticalLift G q) D fR fSource (criticalRoots q) (baseWeight G q βV βE)
    (boundaryWinding G) (completedWeight G q βV βE) hpinned hdegree hboundary
    (completedPotential q) hsquare hparity hpositive
  obtain ⟨U, W, hunit, hgen, hT⟩ := hcompare F hobj hcounts
  exact ⟨D, fG, fR, fSource, fTorus, A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, φ, hpot,
    criticalLift G q, universalLift q, torusCoordinates (E := E), TorusCoordinates_holds,
    false, windingCocycle (E := E), boundaryWinding G, hperiod, hω, hν, hU, hparity,
    hdegree, hboundary, criticalRoots q, criticalRoots_sq q, baseWeight G q βV βE,
    completedWeight G q βV βE, hbase, hpinned, hcritical, hTdegree, hTboundary,
    V4.potentialProductStructure (Dart E), torus_product_fibres_finite (E := E),
    hTnonzero, hJU, hcriticalPotential, hpotential, hsquare, F, hobj, hcounts,
    ⟨U, W, hunit, hgen⟩, hT, hself, hzero⟩

/-- The unchanged target follows from the smaller, explicitly OPEN count construction.
This does not claim that the three paper-faithful audit classes have been formalized. -/
theorem jainFirstConjecture_of_residualCountConstruction
    (h : ResidualCountConstruction) : JainFirstConjecture.{u, v} :=
  jainFirstConjecture_of_openChordConstruction (countLevelConstruction_of_residual h)

end JainFirst.PaperFaithful
