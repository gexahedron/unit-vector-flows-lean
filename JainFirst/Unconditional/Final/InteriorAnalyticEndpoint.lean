module

public import JainFirst.Unconditional.Final.RetractionWitness
public import JainFirst.Unconditional.Final.InteriorAnalyticPremises
public import JainFirst.PaperFaithful.OpenReduction
import all JainFirst.Unconditional.Final.RetractionWitness
import all JainFirst.Unconditional.Final.InteriorAnalyticPremises
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesCounts
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V3.Weights
import all JainFirst.RelativeEvaluation

/-!
# The unchanged Jain target from interior-representative analytic premises

`V4.AnalyticRealization` and `V4.Regularity` ask for realizing Fredholm charts at
configurations whose output angle is `0`; for the selected block geometry these cannot exist
(`JainFirst.Unconditional.Polygon.not_realizes_fredholm_of_cut`). This file is the checked
adapter replacing those fields, ending in the unchanged `JainFirst.JainFirstConjecture`.

The chain is the existing one with two changes:

* `AnalyticPremises` is replaced by `InteriorAnalyticPremises` (same coherence, boundary
  structures and disjoint-pair convention; analytic fields at interior representatives);
* `V4.GraphCountPremises` is replaced by `GraphCountCore`, which is literally its clauses
  after the thirteen analytic ones. Those thirteen are never used by
  `V4.intersection_of_graphCountPremises`; the only consumer of the analytic fields in the
  whole chain is count parity, which is re-proved from one interior representative per
  isolated orbit (`countParity_of_interiorAnalyticFields`).

Every other premise is verbatim: the reduced local premise
`Pearl.OrdinaryLocalPSSRetraction` inside `FinalRetractionWitnessesAt`, the generic torus
premise `N` with `N.Sound`, the three native compactifications and the counted comparison
acceptance. The interior realization clause is retained in the premise but is not consumed.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.Floer.V4 JainFirst.PaperFaithful
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

/-! ### The count core of the V4 root -/

/-- The clauses of `V4.GraphCountPremises` after its thirteen analytic fields, verbatim. -/
def GraphCountCore {V E : Type} [Fintype V] [Fintype E]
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
  V4.BoundaryStructureAt D none J ∧ CriticalTorusPotentialZero G q βT D e he J fDisc ∧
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

/-- `GraphCountCore` drops exactly the thirteen analytic fields. -/
theorem graphCountCore_of_graphCountPremises {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (h : V4.GraphCountPremises G q βV βE D fG fR fSource fTorus) :
    GraphCountCore G q βV βE D fG fR fSource fTorus := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

/-- The analytic-free intersection theorem: its proof is that of
`V4.intersection_of_graphCountPremises`, which never uses the analytic fields. -/
theorem intersection_of_graphCountCore {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (h : GraphCountCore G q βV βE D fG fR fSource fTorus) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨φ, hsourcePotential,
    βT, βU, e, heq, positive, windingCocycle, ν,
    hperiod, hwindingCocycle, hν, hU, hParity, hdegree, hboundary,
    roots, hroot, wBase, wR, hbase, hweights, hcritical,
    hTdegree, hTboundary, J, fDisc, hTnonzero, hJ, hcriticalPotential, hpotential,
    hsquare, F, hobj, hcounts, hext, hgen, hself, hzero⟩ := h
  obtain ⟨hV, hE⟩ := hself
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE βT)).toAddMonoidHom
  let C := monotoneCategory S fSource w hdegree hboundary
  have hmirror := completedComparison_of_exactCountExtension C (fun d ↦ (q d : K))
    roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun d ↦ (q d : K)) hmirror
    .vertex .edge hV hE
  by_contra hn
  exact hn (intersection_of_nontrivial S fSource w hdegree hboundary
    .vertex .edge (hzero hn) hmixed)


/-! ### Count conclusions from the interior premise -/

section Native

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

include hq in
/-- `PaperFaithful.nativeCountConclusions_of_gluing` with the interior premise: the proof is
unchanged except that count parity comes from `countParity_of_interiorAnalyticFields`. -/
theorem nativeCountConclusions_of_interior
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (hA : InteriorAnalyticPremises G D) (hglue : NativeGluingPremises G hc D) :
    NativeCountConclusions G q βV βE D fG fR fSource fTorus := by
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨A, AS, AT, _, hFD, hFS, hFT, _, _, _, hJU, _⟩ := hA
  obtain ⟨hgD, hgS, hgT⟩ := hglue
  let hpar := countParity_of_interiorAnalyticFields D fR A hFD
  let hparS := countParity_of_interiorAnalyticFields S fSource AS hFS
  let hparT := countParity_of_interiorAnalyticFields T fTorus AT hFT
  let : ∀ X (p : V2.decoratedLabels G X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc X) p) := decoratedDiscFinite G hc
  let : ∀ X (p : (V2.decoratedLabels G ∘ some) X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc X) p) := by
    intro X p
    convert sourceDiscFinite G hc X (sourcePointOriginal G X p) using 1; rfl
  let : ∀ _X : Unit, ∀ p : V2.decoratedLabels G none,
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc none) p) := fun _ p ↦ decoratedDiscFinite G hc none p
  have hSp (X : V2.Label) (p : (V2.decoratedLabels G ∘ some) X) :
      ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc) (sourceWeight G q βV βE) X p = 0 := by
    convert sourceEndpointPotential_zero G hc q hq βV βE X
      (sourcePointOriginal G X p) using 1; rfl
  have hbS : WeightedBoundary S fSource (sourceWeight G q βV βE) :=
    ringWeightedBoundary_of_gluing S fSource
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc)
      (sourceWeight G q βV βE) hgS (fun X Y z ↦
        (hSp X ⟨z.val chordStart, z.property.1⟩).trans
          (hSp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  let wT := (completedWeight G q βV βE).comp
    (pullbackClassMap (L := V2.decoratedLabels G)
      (fun _ : Unit ↦ (none : Option V2.Label)))
  have hTp (X : Unit) (p : V2.decoratedLabels G none) :
      ringEndpointPotential (fun _ : Unit ↦ V4.potentialProductStructure (Dart E))
        (fun _ ↦ decoratedMaslov G hc none) wT X p = completedPotential q := by
    exact (ringEndpointPotential_pullback
      (fun _ : Option V2.Label ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE)
      (fun _ : Unit ↦ (none : Option V2.Label)) X p).trans
        (completedEndpoint_formula G hc q hq βV βE D hJU none p)
  have hbT : RingWeightedBoundary T fTorus wT :=
    ringWeightedBoundary_of_gluing T fTorus
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none) wT hgT (fun X Y z ↦
        (hTp X ⟨z.val chordStart, z.property.1⟩).trans
          (hTp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  refine ⟨hpar, hparS, hbS, hparT, hbT, ?_, ?_⟩
  · intro X
    simpa only [decoratedPotential, add_zero] using
      mixedScalarSquare_of_gluing D fR
        (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
        (completedWeight G q βV βE) hpar hgD (decoratedPotential q)
        (completedEndpoint_formula G hc q hq βV βE D hJU) none (some X)
  · exact mixedPositiveStasheff_of_gluing D fR
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
      (completedWeight G q βV βE) none some hgD

end Native

/-! ### The retraction witnesses -/

section Graph

variable (N : TorusNormalizationPremise) (i : ClassesInput)
  (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
    (V2.decoratedLabels i.graph))
  (fG : ∀ X Y, Fintype (D.Generators X Y))
  (fR : V3.PositiveRigidFiniteness D)
  (fS : V3.PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))
  (fT : V3.PositiveRigidFiniteness (CO.universalGeometry i.graph D))

local notation "G" => i.graph
local notation "q" => i.weight
local notation "βV" => i.vertexLift
local notation "βE" => i.edgeLift
local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
local notation "T" => CO.universalGeometry i.graph D
local notation "χ" => CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift
local notation "χR" => completedWeight i.graph i.weight i.vertexLift i.edgeLift
local notation "W" => completedPotential i.weight
local notation "MFCategory" => MatrixFactorization.dgCategoryOver (K := K) (w := W)

local instance (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K M :=
  Module.compHom M (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- `graphCountPremises_of_finalRetractionWitnessesAt` with the interior premise and the
analytic-free count core as conclusion; every other step is unchanged. -/
theorem graphCountCore_of_finalRetractionWitnessesAt (hN : N.Sound)
    (hA : InteriorAnalyticPremises G D) (hg : NativeGluingPremises G i.cubic D)
    (h : FinalRetractionWitnessesAt N i D fG fR fS fT) :
    GraphCountCore G q βV βE D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨hpar, hd, hb, htd, htb, hs, hpos⟩ :=
    nativeCountConclusions_of_interior G i.cubic q i.vertexWeights βV βE
      D fG fR fS fT hA hg
  let C := V3.monotoneCategory S fS χ hd hb
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, hlocal⟩ :=
    h hd hb htd htb hs
  have hSelf : V4.SourceSelfNonzero C :=
    Pearl.sourceSelfNonzero_of_ordinaryLocalPSSRetraction C χ _ _ _ hlocal
  have hco : Function.Injective (CO.completedGraphCOZero G q βV βE D pole fT htd htb
      PT fCOT hCOTpar hCOTbdy) :=
    hN i D fG fT htd htb pole PT fCOT hCOTpar hCOTbdy hnorm
  have hTnonzero := hco.nontrivial
  obtain ⟨hω, hν, hperiod, hU, hcritical, hbase, hpinned⟩ := coefficient_normalization G q βV βE
  let φ := incidentEnumeration G i.cubic
  obtain ⟨-, -, -, -, -, -, -, hJV, hJE, hJT, hJU, hzero⟩ := hA
  have hpot := graph_vertexEdgePotentials_zero G φ q βV βE D hJV hJE i.vertexWeights
  obtain ⟨hcriticalPotential, hpotential⟩ := torus_potentials_product G q βV βE D hJT hJU
  obtain ⟨F, hobj, hcounts⟩ := V4.exists_ownCountFunctor_of_rootWeights G q βV βE
    (criticalLift G q) D fR fS (criticalRoots q) (baseWeight G q βV βE)
    (boundaryWinding G) χR hpinned hd hb W hs hpar hpos
  obtain ⟨U, UTarget, hunit, hgen, hTor⟩ :=
    comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ C .torus (MFCategory) F
      (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
      hco (hcompare F hobj hcounts)
  exact ⟨φ, hpot,
    criticalLift G q, universalLift q, torusCoordinates (E := i.Edge), TorusCoordinates_holds,
    false, windingCocycle (E := i.Edge), boundaryWinding G, hperiod, hω, hν, hU, hpar,
    hd, hb, criticalRoots q, criticalRoots_sq q, baseWeight G q βV βE,
    χR, hbase, hpinned, hcritical, htd, htb, V4.potentialProductStructure (Dart i.Edge),
    torus_product_fibres_finite (E := i.Edge), hTnonzero, hJU, hcriticalPotential, hpotential,
    hs, F, hobj, hcounts, ⟨U, UTarget, hunit, hgen⟩, hTor, hSelf, hzero⟩

end Graph

/-- `FinalRetractionWitnessConstruction N` with `AnalyticPremises` replaced by
`InteriorAnalyticPremises`. Everything else is verbatim. -/
@[expose] def FinalInteriorRetractionWitnessConstruction (N : TorusNormalizationPremise) : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      InteriorAnalyticPremises i.graph D ∧
      FinalRetractionWitnessesAt N i D fG
        (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

/-- The old construction gives the new one for every selected geometry having interior
representatives: the change is a weakening up to that geometric coverage. -/
theorem finalInteriorRetractionWitnessConstruction_of_finalRetractionWitnessConstruction
    (N : TorusNormalizationPremise) (h : FinalRetractionWitnessConstruction N)
    (hcov : ∀ (i : ClassesInput)
      (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph)),
      HasInteriorRepresentatives D) :
    FinalInteriorRetractionWitnessConstruction N := by
  intro i
  obtain ⟨D, fG, hN, hA, hL⟩ := h i
  exact ⟨D, fG, hN, interiorAnalyticPremises_of_analyticPremises i.graph D hA (hcov i D), hL⟩

/-- The count-level construction with the analytic-free core. -/
def CountLevelCore : Prop :=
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
      GraphCountCore G q βV βE D fG fR fSource fTorus

/-- The core suffices for weighted sphere intersection, as in
`V4.weightedSphereIntersection_of_countLevel`. -/
theorem weightedSphereIntersection_of_countLevelCore (h : CountLevelCore) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  obtain ⟨D, fG, fR, fSource, fTorus, hD⟩ := h G hlo hc q he hv βV βE
  exact intersection_of_graphCountCore G q βV βE D fG fR fSource fTorus hD

/-- The interior witnesses and a sound torus premise give the count core for every input. -/
theorem countLevelCore_of_finalInteriorRetractionWitnesses (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalInteriorRetractionWitnessConstruction N) : CountLevelCore := by
  intro V E fV fE neE G hlo hc q he hq βV βE
  let i : ClassesInput :=
    { Vertex := V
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
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hC.1
  let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hC.2.1
  let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hC.2.2
  exact ⟨D, fG, fR, fS, fT, graphCountCore_of_finalRetractionWitnessesAt N i D fG fR fS fT
    hN hA (nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hC) hL⟩

/-- **The adapter.** The unchanged Jain target from the interior-representative analytic
premise, the reduced local retraction premise and any sound torus premise. -/
theorem jainFirstConjecture_of_finalInteriorRetractionWitnesses_of_sound
    (N : TorusNormalizationPremise) (hN : N.Sound)
    (h : FinalInteriorRetractionWitnessConstruction N) : JainFirstConjecture.{u, v} :=
  jainFirst_of_weightedSphereIntersection
    (weightedSphereIntersection_of_countLevelCore
      (countLevelCore_of_finalInteriorRetractionWitnesses N hN h))

end JainFirst.Unconditional
