module

public import JainFirst.Floer.V3.Coherence
public import JainFirst.Floer.V3.Weights
public import JainFirst.Floer.V3.CurvedInsertions
public import JainFirst.Floer.V3.Envelope
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations

/-!
# The tightened count-level root

This is a conditional construction card, not a completed construction of Floer theory.
Its category is formed from actual positive polygon counts. Its envelope and extended
functor are intrinsic twisted-complex constructions, its universal weights are pinned,
and its chord route explicitly requires vanishing of curved torus insertions. All finite
instances are displayed; no arity-zero polygon finiteness instance is used.

Smith's characteristic-two applicability is a separate documented subcard of generation
and generator comparison in `prove2me/interface_cards_v3.json`. The critical point is
degenerate. Neither that card nor this reduction assumes a nondegenerate Hessian.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V3

/-- All tightened premises for one graph datum. The universal torus self-count unit is
cohomological; the additional chain-level curved-insertion law is stated separately in
`OwnCountFunctor`. The torus Maslov function is the sum of the proved equator pairings. -/
def GraphCountPremises' {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))) : Prop :=
  ∃ N : BoundaryNodeData D, PerturbationCoherence D N ∧
  letI := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  letI : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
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
  S.ClassInvariant ∧ T.ClassInvariant ∧ CountParity D fR ∧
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
    (U : (ringMonotoneCategory T fTorus wT hTdegree hTboundary).CohomologicalUnits)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (fDisc : ∀ p : cliffordTorus (Dart E),
      Finite (MaslovTwoEvaluationFiber J (torusMaslov e he) p)),
  Nontrivial ((ringMonotoneCategory T fTorus wT hTdegree hTboundary).HomCohomology () ()) ∧
  BoundaryStructureAt D N none J ∧
  (letI := fDisc
    ∀ p : cliffordTorus (Dart E),
      ringDiscPotential (L := V2.decoratedLabels G) wR none J (torusMaslov e he) p =
        potential) ∧
  ∃ (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR wR none (some X) potential)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR wR none some potential hsquare X),
    OwnCountFunctor D fR wR none some potential hsquare C F hobj
      (potential • (U.cycle ()).val) ∧
    ExactCountExtension' C (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity F .torus ∧
    Function.Bijective (F.cohomologyMap .torus .torus) ∧
    Nontrivial (C.HomCohomology .vertex .vertex) ∧
    Nontrivial (C.HomCohomology .edge .edge) ∧
    (¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
      ∀ t x, (D.pairData (some .vertex) (some .edge)).hamiltonian (t, x) = 0)

/-- The open simultaneous construction for every compatible weighted graph and every pair
of prescribed lifts. All generator and rigid-fibre instances are explicitly existentially
bound. The three rigid-fibre witnesses cover only positive arities. -/
def CountLevelConstruction' : Prop :=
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
      GraphCountPremises' G q βV βE D fG fR fSource fTorus

/-- The tightened root implies the original, universe-polymorphic weighted intersection
target. The completion comparison is proved using the intrinsic twisted envelope above.
No triangulated realization category or arbitrary shifted-Hom square is supplied. -/
theorem weightedSphereIntersection_of_countLevel' (h : CountLevelConstruction') :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  obtain ⟨D, fG, fR, fSource, fTorus, N, hcoh, βT, βU, e, heq, positive, windingCocycle, ν,
    hperiod, hwindingCocycle, hν, hU, hInvS, hInvT, hParity, hdegree, hboundary,
    roots, hroot, wBase, wR,
    hbase, hweights, hcritical, hTdegree, hTboundary, U, J, fDisc, hTnonzero, hJ, hpotential,
    hsquare, F, hobj, hcounts, hext, hgen, hV, hE, hzero⟩ :=
      h G hlo hc q he hv βV βE
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE βT)).toAddMonoidHom
  let C := monotoneCategory S fSource w hdegree hboundary
  have hmirror := completedComparison_of_exactCountExtension' C (fun d ↦ (q d : K))
    roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun d ↦ (q d : K)) hmirror
    .vertex .edge hV hE
  by_contra hn
  exact hn (intersection_of_nontrivial S fSource w hdegree hboundary
    .vertex .edge (hzero hn) hmixed)

end JainFirst.Floer.V3
