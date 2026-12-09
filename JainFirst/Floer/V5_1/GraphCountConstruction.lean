module

public import JainFirst.Floer.V5_1.Energy
public import JainFirst.Floer.V5_1.FlowCoherence
public import JainFirst.Floer.V5_1.TransferGeneration
public import JainFirst.Floer.V5_1.CurvatureInsertions
public import JainFirst.Floer.V5_1.AlgebraFunctor
public import JainFirst.Floer.V5_1.Tilt
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.TransferGeneration
import all JainFirst.Floer.V5_1.CurvatureInsertions
import all JainFirst.Floer.V5_1.AlgebraFunctor
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.MatrixFactorizationDG

/-!
# V5.1: the audited hybrid conditional root

The source has cohomological units, not strict Morse-minimum identities. BF8 derives
intrinsic generation from explicit finite corrected bar factorizations. The same twisted
functor has a unit homotopy. Higher universal curvature insertions are an independent
open clause, and cannot be dropped merely by setting the counted nullary coefficient to zero.

Native counts use the interior K equation. Its support adds no asymptotic generators.
The native operator, its regularity and index, fixed end weights, and flow coherence
are simultaneous guards. TILT is discharged by the actual embedding theorem before
invoking the remaining construction at a prescribed explicit product rotation.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V5_1

universe v

open V5

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
  (D : HybridFloerGeometry G g) (P : CountPresentation D) (fR : RigidFiniteness D P)
  [∀ X Y, Fintype (D.Generators X Y)]

/-- Same-count mirror inputs with homotopy units and a precise algebraic transfer obligation.
Every functor block is fixed to the actual counts. Its existence has a proved algebraic
constructor, using the native source classes and pinned weights. -/
def HybridMirrorPremises' (hm : MorseAdmissible D.morse)
    (q roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ) :
    Prop :=
  ∃ (hd : CountParity D P fR) (hb : SourceBoundary D P fR w),
    let C := sourceCategory D P fR w hd hb
    let potential := completedPotential q roots
    let B := (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).toAInfinity
    ∃ (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)
      (F : C.ParityFunctor B)
      (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X)
      (U : C.CohomologicalUnits) (UT : (twistedCategory C).CohomologicalUnits),
      (∀ X, (U.cycle X).val =
        Finsupp.single (minimumGenerator G g D.morse hm (some X)) 1) ∧
      OwnCountComponents D P fR wR potential hsquare C F hobj ∧
      MixedBoundaryWithCurvature D P fR hm wR potential ∧
      HigherUniversalM0Cancellation D P fR hm wR potential ∧
      V4.UnitPreservingHomotopy C B F U
        (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).units ∧
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B)
        (twistedFunctor C B F) UT (V4.twistedMatrixFactorizationUnits potential) ∧
      FiniteBarCorrections C .torus ∧
      (∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X .torus X)) ∧
      Function.Bijective (F.cohomologyMap .torus .torus) ∧ V4.SourceSelfNonzero C

/-- The corrected cohomological-unit route forces actual vertex-edge intersection.
All corrections and unit homotopies remain explicit open hypotheses in the premise. -/
theorem intersection_of_hybridMirrorPremises' (hm : MorseAdmissible D.morse)
    (q roots : Dart E → Kˣ) (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ)
    (h : HybridMirrorPremises' D P fR hm q roots w wR) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨hd, hb, hsquare, F, hobj, U, UT, hminimum, hcounts, hcurved, hinsert, hunit,
    htwunit, hcorr, hbar, hgen, hV, hE⟩ := h
  let C := sourceCategory D P fR w hd hb
  let potential := completedPotential q roots
  let B := (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).toAInfinity
  have hext : V4.ExactCountExtension C B F .torus :=
    exactCountExtension_of_cohomologicalUnits C B F U UT
      (V4.twistedMatrixFactorizationUnits potential) .torus htwunit hbar hcorr
  have hmirror := V4.completedComparison_of_exactCountExtension C
    (fun i ↦ (q i : K)) roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun i ↦ (q i : K))
    hmirror .vertex .edge hV hE
  obtain ⟨p⟩ := nonempty_generators_of_nontrivial D P fR w hd hb .vertex .edge hmixed
  exact intersection_of_generator D p

/-- All geometric, analytic, coefficient and algebraic clauses use the same native datum.
Every finite generator, rigid-count and J0 evaluation witness is explicitly shared. -/
def GraphCountPremisesHybrid'
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (H : InteriorHamiltonians (E := E))
    (F : FlowData (V := V) (E := E)) : Prop :=
  TiltedTorusPremises G φ g ∧ TorusDiscTransport (G := G) (g := g) ∧
  ∃ hm : MorseAdmissible D.morse,
    BoundaryCollars D ∧ PearlSelf D ∧ MatchesEnds D ∧
    InteriorRegularizing D H ∧ CoherentPolygons D H ∧
    SmoothFlows F ∧ MorseFlows D F ∧ FlowCoherence F ∧ NativeCounts D H φ F P ∧
    ∃ (W : EndWeightData D) (A : NativeAnalyticData D H φ F),
    FullAnalyticRealization D H φ F W A ∧ Regularity D H φ F A ∧
    IndexGrading D H φ F A ∧ EnergyControl D H φ F A ∧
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
    HybridMirrorPremises' D P fR hm q roots w wR

/-- The complete graph premise implies actual intersection for precisely this datum. -/
theorem intersection_of_graphCountPremisesHybrid'
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (H : InteriorHamiltonians (E := E))
    (F : FlowData (V := V) (E := E))
    (h : GraphCountPremisesHybrid' D P fR q βV βE φ H F) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨htilt, htransport, hm, hcollar, hpearl, hends, hsupport, hcoh, hsmooth,
    hflows, hflowcoh, hnative, W, A, hreal, hreg, hindex, henergy,
    βT, βU, roots, hroot, e, he, w, ν, wR, hbase, hweights,
    hnorm, fV, fT, hpot, hring, hmirror⟩ := h
  exact intersection_of_hybridMirrorPremises' D P fR hm q roots hroot w wR hmirror

/-- The actual explicit product rotation specified by TILT. -/
abbrev tiltPlacement (s : Dart E → ℝ) : TorusPlacement E :=
  JainFirst.TiltedTorus.productRotation
    (fun d ↦ JainFirst.TiltedTorus.slopeRotation (s d))

/-- Open assembly at a prescribed TILT rotation. This avoids asking an analytic card to
construct TILT again, and restricts placements to actual product rotations. -/
def CountLevelConstructionHybrid' : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ),
    TiltedTorusPremises G φ (tiltPlacement s) →
    ∃ (D : HybridFloerGeometry G (tiltPlacement s)) (H : InteriorHamiltonians (E := E))
      (F : FlowData (V := V) (E := E)) (P : CountPresentation D)
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : RigidFiniteness D P),
      letI := fG
      GraphCountPremisesHybrid' D P fR q βV βE φ H F

/-- The V5.1 root implies the exact unchanged universe-polymorphic weighted intersection.
TILT is proved; the conditional analytic/algebraic assembly remains the sole open premise. -/
theorem weightedSphereIntersection_of_countLevelHybrid'
    (h : CountLevelConstructionHybrid') : WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  by_contra hn
  obtain ⟨φ, s, htilt⟩ := exists_tiltedTorusPremises G hc hlo hn
  obtain ⟨D, H, F, P, fG, fR, hD⟩ := h G hlo hc q he hv βV βE hn φ s htilt
  let := fG
  exact hn (intersection_of_graphCountPremisesHybrid' D P fR q βV βE φ H F hD)

end JainFirst.Floer.V5_1
