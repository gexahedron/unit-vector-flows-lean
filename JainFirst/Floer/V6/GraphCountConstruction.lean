module

public import JainFirst.Floer.V6.AlgebraFunctor
public import JainFirst.Floer.V6.Coherence
public import JainFirst.Floer.V5_1.TransferGeneration
import all JainFirst.Floer.V6.Counts
import all JainFirst.Floer.V6.Coefficients
import all JainFirst.Floer.V5_1.TransferGeneration
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.MatrixFactorizationDG

import all JainFirst.Floer.V6.Geometry

/-!
# V6: a conditional count-level root with double tilt and node bubbles

The probe has the universal completed character; the source torus has the transported
critical character. They have separate supports and an intersection basis. Native
positive trees have no nullary disc vertices. The analytic justification of the node
convention remains open: it is NOT inferred from that syntactic restriction.

The two assumed mixed identities are positive Stasheff and the scalar strip square.
The algebraic constructor and V5.1's intrinsic generation argument are reused. The
unit homotopies, generation, torus comparison, and native count identities remain
explicit hypotheses. Their separate geometric gaps are recorded in the V6 catalogue;
in particular neither Theorem C nor the boundary ledger is proved by this file.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V6

universe v

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : DoubleTilt E}
  (D : Geometry G g) (P : CountPresentation D) (fR : RigidFiniteness D P)
  [∀ X Y, Fintype (D.Generators X Y)]

/-- Each of the four labelled self-pairs uses an actual Morse function. -/
def MorseDataAdmissible : Prop :=
  ∀ X, IsMorse (V5.braneModel V E (V2.decoration X)) (D.morse.function X)

/-- All algebraic assumptions concern this table's actual source and mixed components.
Cohomological unitality is an independent geometric unit-homotopy input. -/
def MirrorPremisesV6 (q roots : Dart E → Kˣ)
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : CountClass (G := G) (g := g) →+
      Additive (EquatorJacobian.Completion roots)ˣ) : Prop :=
  ∃ (hd : CountParity D P fR) (hb : SourceBoundary D P fR w),
    let C := sourceCategory D P fR w hd hb
    let potential := V5.completedPotential q roots
    let B := (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).toAInfinity
    ∃ (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential),
      MixedPositiveStasheff D P fR wR ∧
      ∃ (F : C.ParityFunctor B)
        (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X)
        (U : C.CohomologicalUnits) (UT : (twistedCategory C).CohomologicalUnits),
        OwnCountComponents D P fR wR potential hsquare C F hobj ∧
        V4.UnitPreservingHomotopy C B F U
          (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).units ∧
        V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B)
          (twistedFunctor C B F) UT (V4.twistedMatrixFactorizationUnits potential) ∧
        V5_1.FiniteBarCorrections C .torus ∧
        (∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X .torus X)) ∧
        Function.Bijective (F.cohomologyMap .torus .torus) ∧ V4.SourceSelfNonzero C

/-- The V5.1 algebraic spine applies to the actual V6 count category and functor. -/
theorem intersection_of_mirrorPremisesV6
    (q roots : Dart E → Kˣ) (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (wR : CountClass (G := G) (g := g) →+
      Additive (EquatorJacobian.Completion roots)ˣ)
    (h : MirrorPremisesV6 D P fR q roots w wR) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨hd, hb, hsquare, hpositive, F, hobj, U, UT, hcounts, hunit,
    htwunit, hcorr, hbar, hgen, hV, hE⟩ := h
  let C := sourceCategory D P fR w hd hb
  let potential := V5.completedPotential q roots
  let B := (MatrixFactorization.dgCategoryOver (K := K) (w := potential)).toAInfinity
  have hext : V4.ExactCountExtension C B F .torus :=
    V5_1.exactCountExtension_of_cohomologicalUnits C B F U UT
      (V4.twistedMatrixFactorizationUnits potential) .torus htwunit hbar hcorr
  have hmirror := V4.completedComparison_of_exactCountExtension C
    (fun i ↦ (q i : K)) roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun i ↦ (q i : K))
    hmirror .vertex .edge hV hE
  obtain ⟨p⟩ := nonempty_generators_of_nontrivial D P fR w hd hb .vertex .edge hmixed
  exact intersection_of_generator D p

/-- One simultaneous native realization. None of the analytic consequences in the
catalogue is silently deduced from node-forgetfulness or from the count convention. -/
def GraphCountPremisesV6 (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (H : V5_1.InteriorHamiltonians (E := E))
    (flow : V5.FlowData (V := V) (E := E)) : Prop :=
  TiltPlus G φ g ∧ MorseDataAdmissible D ∧ V5.SmoothFlows flow ∧
  NodeCompatiblePerturbations D H ∧ NativeCounts D H φ flow P ∧
  ∃ (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g (some .torus))) (twistingClass q))
    (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g none)) (twistingClass q))
    (roots : Dart E → Kˣ) (_hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : CountClass (G := G) (g := g) →+ (Dart E → ℤ))
    (wR : CountClass (G := G) (g := g) →+
      Additive (EquatorJacobian.Completion roots)ˣ),
    CompatibleBaseEvaluation G g q βV βE βT βU w ∧
    PinnedWeights G g roots w ν wR ∧ NormalizedTorusCharacters G g q roots βT βU e he ν ∧
    ∃ (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
      (fT : ∀ p : labels G g (some .torus), Finite (MaslovTwoEvaluationFiber
        (V4.potentialProductStructure (Dart E))
        (V5.torusMaslov G g.objectPlacement e he) p))
      (fU : ∀ p : labels G g none, Finite (MaslovTwoEvaluationFiber
        (V4.potentialProductStructure (Dart E))
        (V5.torusMaslov G g.probePlacement e he) p)),
      V5.SourcePotentialsZero G g.objectPlacement q βV βE βT φ e he fV fT ∧
      (letI := fU
        ∀ p : labels G g none,
          V3.ringDiscPotential (L := labels G g) wR none
            (V4.potentialProductStructure (Dart E))
            (V5.torusMaslov G g.probePlacement e he) p = V5.completedPotential q roots) ∧
      MirrorPremisesV6 D P fR q roots w wR

/-- The native premises imply intersection through their explicit count-level equations. -/
theorem intersection_of_graphCountPremisesV6 (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (H : V5_1.InteriorHamiltonians (E := E))
    (flow : V5.FlowData (V := V) (E := E))
    (h : GraphCountPremisesV6 D P fR q βV βE φ H flow) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨htilt, hmorse, hsmooth, hnode, hnative, βT, βU, roots, hroot, e, he, w, ν, wR,
    hbase, hpinned, hnorm, fV, fT, fU, hpot, hprobe, hmirror⟩ := h
  exact intersection_of_mirrorPremisesV6 D P fR q roots hroot w wR hmirror

/-- OPEN simultaneous construction, with no tilt antecedent that could be vacuous.
The small-universe graph quantifier is lifted by the already checked universe reduction. -/
def CountLevelConstructionV6 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∃ (g : DoubleTilt E) (D : Geometry G g) (H : V5_1.InteriorHamiltonians (E := E))
      (flow : V5.FlowData (V := V) (E := E)) (P : CountPresentation D)
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : RigidFiniteness D P)
      (φ : ∀ v, Fin 3 ≃ G.Incident v),
      letI := fG
      GraphCountPremisesV6 D P fR q βV βE φ H flow

/-- The exact universe-polymorphic target follows from the explicit OPEN V6 construction. -/
theorem weightedSphereIntersection_of_countLevelV6 (h : CountLevelConstructionV6) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  by_contra hn
  obtain ⟨g, D, H, flow, P, fG, fR, φ, hD⟩ := h G hlo hc q he hv βV βE hn
  let := fG
  exact hn (intersection_of_graphCountPremisesV6 D P fR q βV βE φ H flow hD)

end JainFirst.Floer.V6
