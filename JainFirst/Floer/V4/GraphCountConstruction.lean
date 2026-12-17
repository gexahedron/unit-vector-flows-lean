module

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
# The audited V4 conditional root

All counts, supports, weights, mixed matrices and functor components belong to one
geometric datum. Regular index-zero rigid points and the actual index grading are explicit
analytic inputs. Domain perturbations are consistent at stable boundary components, and
vertex/edge as well as critical-torus disc potentials vanish for the actual boundary data.
The mixed higher equation is positive Stasheff alone. Unit preservation is an explicit
homotopy in the intrinsic twisted envelope. No strict unit is requested of chord counts.

Smith's applicability is literature-verified in `prove2me/smith_char2_check.md`; the twisted
extension and auxiliary-data comparison are its two recorded caveats, not Lean axioms.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V4

/-- The two nonvanishing inputs concern the actual source count category. -/
def SourceSelfNonzero {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label}
    (C : AInfinityCategory Q) : Prop :=
  Nontrivial (C.HomCohomology .vertex .vertex) ∧
    Nontrivial (C.HomCohomology .edge .edge)

/-- The chosen pair Hamiltonian vanishes when the two actual supports are disjoint. -/
def DisjointPairHamiltonian {V E : Type} [Fintype E] (G : Graph V E)
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (D.pairData (some .vertex) (some .edge)).hamiltonian (t, x) = 0

/-- Simultaneous open premises for one graph datum. Every analytic card concerns this D
or its literal pullbacks. Actual disc potentials are separate from nullary polygon counts. -/
def GraphCountPremises {V E : Type} [Fintype V] [Fintype E]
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
  ∃ (A : AnalyticData D) (AS : AnalyticData S) (AT : AnalyticData T),
  PerturbationCoherence D ∧
  AnalyticRealization D A ∧ Regularity D A ∧ IndexGrading D A ∧
  AnalyticRealization S AS ∧ Regularity S AS ∧ IndexGrading S AS ∧
  AnalyticRealization T AT ∧ Regularity T AT ∧ IndexGrading T AT ∧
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
def CountLevelConstruction : Prop :=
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
      GraphCountPremises G q βV βE D fG fR fSource fTorus

/-- The premises for one graph already force intersection. In particular a disjoint
or empty-generator fake cannot satisfy these premises; no unproved V3 root is invoked. -/
theorem intersection_of_graphCountPremises {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (h : GraphCountPremises G q βV βE D fG fR fSource fTorus) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, φ, hsourcePotential,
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

/-- The corrected root implies the original universe-polymorphic target. The proof uses
mixed matrices and homotopies, without any strict unit or curvature insertion on chords. -/
theorem weightedSphereIntersection_of_countLevel (h : CountLevelConstruction) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  obtain ⟨D, fG, fR, fSource, fTorus, hD⟩ := h G hlo hc q he hv βV βE
  exact intersection_of_graphCountPremises G q βV βE D fG fR fSource fTorus hD

end JainFirst.Floer.V4
