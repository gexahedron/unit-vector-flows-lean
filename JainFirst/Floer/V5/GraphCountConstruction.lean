module

public import JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Counts
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.MatrixFactorizationDG

/-!
# The hybrid H = 0 conditional root

Under disjointness, construct one native pearl/transverse datum on the placed supports.
The source category and all mixed matrices and mirror components use its very same counts.
Strict units are the actual Morse minima. The unit-in-image input supplies generation by
the proved strict-unit bar criterion. V4 then supplies the intrinsic twisted extension,
completed mirror comparison and matrix-factorization nonorthogonality.

This file proves a reduction, not the existence of the hybrid construction. In particular
native analytic realization and the own-count Smith/generation inputs remain open.
The target is the unchanged universe-polymorphic `WeightedSphereIntersection`.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V5

universe u v u' v' w

/-- Strict functor units: the unary component preserves units on chains and every higher
component vanishes if a source input is a unit. These are explicit open count equations. -/
def StrictFunctorUnits {k : Type w} [CommRing k] [CharP k 2]
    {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} k O}
    {Q' : ParityLinearQuiver.{u', v', w} k O'}
    (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
    (U : C.StrictUnits) (W : B.StrictUnits) : Prop :=
  (∀ X, F.component.first X X (U.unit X) = W.unit (F.obj X)) ∧
    ∀ (n : ℕ) (X : Fin (n + 3) → O) (x : Fin (n + 2) → Q.ambient)
      (i : Fin (n + 2)), X i.castSucc = X i.succ →
      x i = Q.ι (X i.castSucc) (X i.castSucc) (U.unit (X i.castSucc)) →
      F.component.extend X x = 0

/-- Chain-level preservation gives the exact cohomological-unit premise used by V4. -/
theorem cohomologicallyUnital_of_strictFunctorUnits
    {k : Type w} [CommRing k] [CharP k 2]
    {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} k O}
    {Q' : ParityLinearQuiver.{u', v', w} k O'}
    (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
    (U : C.StrictUnits) (W : B.StrictUnits) (h : StrictFunctorUnits C B F U W) :
    F.IsCohomologicallyUnital U.toCohomologicalUnits W.toCohomologicalUnits := by
  intro X
  rw [ParityFunctor.cohomologyMap_class]
  apply congrArg (B.cohomologyClass _ _)
  apply Subtype.ext
  exact h.1 X

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
  (D : HybridFloerGeometry G g) (P : CountPresentation D) (fR : RigidFiniteness D P)
  [∀ X Y, Fintype (D.Generators X Y)]

/-- Exact own-count mirror inputs for one hybrid source. Generation and the completed
mirror comparison are conclusions, not premises. The minimum and bar inputs refer to U. -/
def HybridMirrorPremises (hm : MorseAdmissible D.morse)
    (q roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ) :
    Prop :=
  ∃ (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w),
    let C := sourceCategory D P fR w hdegree hboundary
    let potential := completedPotential q roots
    let B := (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).toAInfinity
    let W := V4.dgStrictUnits (MatrixFactorization.dgCategoryOver (K := K) (w := potential))
    ∃ (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)
      (F : C.ParityFunctor B)
      (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X)
      (U : C.StrictUnits),
      (∀ X, U.unit X = Finsupp.single (minimumGenerator G g D.morse hm (some X)) 1) ∧
      OwnCountComponents D P fR wR potential hsquare C F hobj ∧
      MixedPositiveStasheff D P fR wR ∧
      StrictFunctorUnits C B F U W ∧
      (∀ X, U.toCohomologicalUnits.unitClass X ∈
        Set.range (TwoSidedBar.evaluateHomology C X .torus X)) ∧
      Function.Bijective (F.cohomologyMap .torus .torus) ∧ V4.SourceSelfNonzero C

/-- The algebraic core forces intersection for this very hybrid datum. No continuation
is needed: its mixed vertex-edge basis already consists of actual intersection points. -/
theorem intersection_of_hybridMirrorPremises (hm : MorseAdmissible D.morse)
    (q roots : Dart E → Kˣ) (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ)
    (h : HybridMirrorPremises D P fR hm q roots w wR) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨hd, hb, hsquare, F, hobj, U, hminimum, hcounts, hpositive, hstrict,
    hbar, hgen, hV, hE⟩ := h
  let C := sourceCategory D P fR w hd hb
  let B := (MatrixFactorization.dgCategoryOver (K := K)
    (w := completedPotential q roots)).toAInfinity
  let W := V4.dgStrictUnits (MatrixFactorization.dgCategoryOver (K := K)
    (w := completedPotential q roots))
  let : ∀ X, Module.Finite K ((sourceQuiver D).hom .torus X) := by
    intro X
    change Module.Finite K (D.Generators (some .torus) (some X) →₀ K)
    infer_instance
  have hext : V4.ExactCountExtension C B F .torus :=
    exactCountExtension_of_strictUnits_and_bar C B F U W .torus
      (cohomologicallyUnital_of_strictFunctorUnits C B F U W hstrict) hbar
  have hmirror := V4.completedComparison_of_exactCountExtension C
    (fun i ↦ (q i : K)) roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun i ↦ (q i : K))
    hmirror .vertex .edge hV hE
  obtain ⟨p⟩ := nonempty_generators_of_nontrivial D P fR w hd hb .vertex .edge hmixed
  exact intersection_of_generator D p

/-- Simultaneous geometric and algebraic inputs. Every count uses D and the one flow family
F; every finiteness instance is explicitly bound and reused. TILT transport, the J₀ product
disc bridge, all native analytic counts and the Smith inputs remain open obligations. -/
def GraphCountPremisesHybrid
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E)) : Prop :=
  TiltedTorusPremises G φ g ∧ TorusDiscTransport (G := G) (g := g) ∧
  ∃ hm : MorseAdmissible D.morse,
    MorseGrading D ∧ BoundaryCollars D ∧ PearlSelf D ∧ MatchesEnds D ∧
    CoherentPolygons D ∧ SmoothFlows F ∧ MorseFlows D F ∧ NativeCounts D φ F P ∧
    ∃ (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
      (roots : Dart E → Kˣ) (_hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
      (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
      (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
      (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
      (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ),
    CompatibleBaseEvaluation G g q βV βE βT βU w ∧
    PinnedWeights G g roots w ν wR ∧
    NormalizedTorusCharacters G g q roots βT βU e he ν ∧
    ∃ (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
      (fT : ∀ p : placedLabels G g .torus, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p)),
    SourcePotentialsZero G g q βV βE βT φ e he fV fT ∧
    (letI := fT
      ∀ p : placedLabels G g .torus,
        V3.ringDiscPotential (L := decoratedLabels G g) wR none
          (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p =
            completedPotential q roots) ∧
    HybridMirrorPremises D P fR hm q roots w wR

/-- The geometric guards cannot bypass the same-datum algebraic contradiction. -/
theorem intersection_of_graphCountPremisesHybrid
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    (h : GraphCountPremisesHybrid D P fR q βV βE φ F) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨htilt, htransport, hm, hgrading, hcollar, hpearl, hends, hcoh, hsmooth,
    hflows, hnative, βT, βU, roots, hroot, e, he, w, ν, wR, hbase, hweights,
    hnorm, fV, fT, hpot, hring, hmirror⟩ := h
  exact intersection_of_hybridMirrorPremises D P fR hm q roots hroot w wR hmirror

/-- The open construction is needed only under disjointness. Same-support pairs use Morse
critical points, distinct supports use actual corners, and H is identically zero everywhere. -/
def CountLevelConstructionHybrid : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E)
      (D : HybridFloerGeometry G g) (F : FlowData (V := V) (E := E))
      (P : CountPresentation D) (fG : ∀ X Y, Fintype (D.Generators X Y))
      (fR : RigidFiniteness D P),
      letI := fG
      GraphCountPremisesHybrid D P fR q βV βE φ F

/-- The checked hybrid reduction retains the exact original target in every universe.
Its sole hypothesis is the explicitly open simultaneous hybrid construction. -/
theorem weightedSphereIntersection_of_countLevelHybrid (h : CountLevelConstructionHybrid) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  by_contra hn
  obtain ⟨φ, g, D, F, P, fG, fR, hD⟩ := h G hlo hc q he hv βV βE hn
  let := fG
  exact hn (intersection_of_graphCountPremisesHybrid D P fR q βV βE φ F hD)

end JainFirst.Floer.V5
