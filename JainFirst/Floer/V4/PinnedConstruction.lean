module

public import JainFirst.Floer.V4.PinnedRegularity
public import JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V4.GraphCountConstruction
public import JainFirst.Floer.V4.CountFunctor
public import JainFirst.Floer.V4.Envelope
public import JainFirst.Floer.V4.Regularity
public import JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.RelativeEvaluation

/-!
# The conditional root with pinned Sobolev ends

This strengthens the existing V4 root by selecting chordwise small positive weights,
weighted norm realizations, and the same nonlinear operators for regularity and grading.
All algebraic, count, coefficient and geometric premises of V4 are retained verbatim.
The source and universal-self weight data are literal restrictions of the data for D.
The forgetful reduction reuses the checked V4 proof; no analytic existence is inferred.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V4

/-- Restriction to a literal label pullback changes neither chords nor their weights. -/
def EndWeightData.pullback {E H M O P : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L : O → Set M}
    (D : FloerGeometry (form := form) L) (W : EndWeightData D) (j : P → O) :
    EndWeightData (V2.pullbackGeometry D j) where
  center X Y g := W.center (j X) (j Y) g
  weight X Y g := W.weight (j X) (j Y) g
  gap X Y g := W.gap (j X) (j Y) g

/-- Simultaneous open premises for one graph datum. Every analytic card concerns this D
or its literal pullbacks. Actual disc potentials are separate from nullary polygon counts. -/
def GraphCountPremisesPinned {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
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
  ∃ (P : EndWeightData D)
    (A : AnalyticDataPinned D) (AS : AnalyticDataPinned S) (AT : AnalyticDataPinned T),
  PerturbationCoherence D ∧
  AnalyticRealizationPinned D P A ∧
  Regularity D (AnalyticDataPinned.toAnalyticData D A) ∧
  IndexGrading D (AnalyticDataPinned.toAnalyticData D A) ∧
  AnalyticRealizationPinned S (P.pullback D some) AS ∧
  Regularity S (AnalyticDataPinned.toAnalyticData S AS) ∧
  IndexGrading S (AnalyticDataPinned.toAnalyticData S AS) ∧
  AnalyticRealizationPinned T (P.pullback D (fun _ : Unit ↦ none)) AT ∧
  Regularity T (AnalyticDataPinned.toAnalyticData T AT) ∧
  IndexGrading T (AnalyticDataPinned.toAnalyticData T AT) ∧
  ∃ φ : ∀ v, Fin 3 ≃ G.Incident v,
  VertexEdgePotentialsZero G q βV βE D φ ∧
  ∃ (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : TorusCoordinates e)
    (positive : Bool)
    (windingCocycle : ∀ _i : Dart E,
      (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (cliffordTorus (Dart E))))
        (ModuleCat.of ℤ ℤ)).X 1 ⟶ ModuleCat.of ℤ ℤ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ)),
  TorusPeriodNormalization G e he ν ∧
  WindingRepresentative e positive windingCocycle ∧ UniversalBoundaryWinding G ν windingCocycle ∧
  TorusLiftNormalization q e he βU ∧
  CountParity D fR ∧
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE βT)).toAddMonoidHom
  ∃ (hdegree : CountParity S fSource) (hboundary : WeightedBoundary S fSource w),
  let C := monotoneCategory S fSource w hdegree hboundary
  ∃ (roots : Dart E → Kˣ) (_hroot : ∀ d, (roots d : K) ^ 2 = (q d : K))
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive (EquatorJacobian.Completion roots)ˣ),
  CompatibleBaseEvaluation G q βV βE βT βU wBase ∧
  PinnedWeights G q roots βV βE βT wBase ν wR ∧
  CriticalLiftNormalization G q roots ν βT βU ∧
  let potential := algebraMap (EquatorJacobian.Laurent (Dart E) K)
    (EquatorJacobian.Completion roots) (EquatorJacobian.laurentPotential (fun d ↦ (q d : K)))
  let wT := wR.comp (pullbackClassMap (L := V2.decoratedLabels G)
    (fun _ : Unit ↦ (none : Option V2.Label)))
  ∃ (hTdegree : CountParity T fTorus) (hTboundary : RingWeightedBoundary T fTorus wT)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (fDisc : ∀ p : cliffordTorus (Dart E),
      Finite (MaslovTwoEvaluationFiber J (torusMaslov e he) p)),
  Nontrivial ((ringMonotoneCategory T fTorus wT hTdegree hTboundary).HomCohomology () ()) ∧
  BoundaryStructureAt D none J ∧ CriticalTorusPotentialZero G q βT D e he J fDisc ∧
  (letI := fDisc
    ∀ p : cliffordTorus (Dart E),
      ringDiscPotential (L := V2.decoratedLabels G) wR none J (torusMaslov e he) p =
        potential) ∧
  ∃ (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR wR none (some X) potential)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR wR none some potential hsquare X),
    OwnCountFunctor D fR wR none some potential hsquare C F hobj ∧
    ExactCountExtension C (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity F .torus ∧
    Function.Bijective (F.cohomologyMap .torus .torus) ∧
    SourceSelfNonzero C ∧ DisjointPairHamiltonian G D

/-- The open simultaneous construction for every compatible weighted graph and every pair
of prescribed lifts. All generator and rigid-fibre instances are explicitly existentially
bound. The three rigid-fibre witnesses cover only positive arities. -/
def CountLevelConstructionPinned : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label)))
      (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      GraphCountPremisesPinned G q βV βE D fG fR fSource fTorus

/-- The stronger graph premise retains every V4 premise on the same underlying operators. -/
theorem graphCountPremises_of_pinned {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (h : GraphCountPremisesPinned G q βV βE D fG fR fSource fTorus) :
    GraphCountPremises G q βV βE D fG fR fSource fTorus := by
  obtain ⟨P, A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, hrest⟩ := h
  exact ⟨AnalyticDataPinned.toAnalyticData D A, AnalyticDataPinned.toAnalyticData _ AS,
    AnalyticDataPinned.toAnalyticData _ AT, hcoh,
    analyticRealization_of_pinned D P A hreal, hreg, hindex,
    analyticRealization_of_pinned _ _ AS hrealS, hregS, hindexS,
    analyticRealization_of_pinned _ _ AT hrealT, hregT, hindexT, hrest⟩

/-- Forget the additional analytic restrictions, without changing any geometric witness. -/
theorem countLevelConstruction_of_pinned (h : CountLevelConstructionPinned) :
    CountLevelConstruction := by
  intro V E _ _ _ G hlo hc q he hv βV βE
  obtain ⟨D, fG, fR, fSource, fTorus, hD⟩ := h G hlo hc q he hv βV βE
  exact ⟨D, fG, fR, fSource, fTorus,
    graphCountPremises_of_pinned G q βV βE D fG fR fSource fTorus hD⟩

/-- The pinned conditional root implies the unchanged universe-polymorphic target,
by the existing V4 reduction. Construction of the root remains open. -/
theorem weightedSphereIntersection_of_countLevelPinned (h : CountLevelConstructionPinned) :
    WeightedSphereIntersection.{v} :=
  weightedSphereIntersection_of_countLevel (countLevelConstruction_of_pinned h)

end JainFirst.Floer.V4
