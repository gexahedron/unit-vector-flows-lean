module

public import JainFirst.Unconditional.Final.DirectAnalytic
public import JainFirst.PaperFaithful.ClassesAssembly
public import JainFirst.Floer.V4.GraphCountConstruction
public import JainFirst.Floer.GraphWeights
import all JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V3.Weights
import all JainFirst.RelativeEvaluation

/-!
# The direct endpoint

`V4.intersection_of_graphCountPremises` reads only these fields of `V4.GraphCountPremises`:
the source parity and boundary (to form `C := monotoneCategory S fS χ hd hb`), the critical
roots, a functor `F` with `ExactCountExtension C MF F .torus` and
`Bijective (F.cohomologyMap .torus .torus)`, `SourceSelfNonzero C` and
`DisjointPairHamiltonian G D`. Every other field (the thirteen analytic fields, coherence,
vertex/edge and torus potentials, universal-torus parity, boundary and self-nonvanishing,
the coefficient normalizations other than `PinnedWeights`) is destructured and discarded.

This file states the witness premise that supplies exactly the consumed fields and proves
the unchanged `JainFirstConjecture` from it without passing through
`V4.GraphCountPremises`, so no unused slot has to be filled:

* `DirectWitnessesAt` (for one input and one geometry) is the conjunction of
  - `DirectSelfNonzeroAt`: `V4.SourceSelfNonzero C`;
  - `DirectUnitGenerationAt`: for every own-count functor `F`, a unit-preserving homotopy
    between cohomological units of the two twisted envelopes and torus split generation;
  - `DirectTorusBijectiveAt`: for every own-count functor `F`, bijectivity of
    `F.cohomologyMap .torus .torus`;
  each under the same universally quantified count hypotheses as
  `PaperFaithful.FinalOrdinaryPearlWitnessesAt` (source parity and boundary, universal-torus
  parity and ring boundary, mixed scalar squares);
* `DirectWitnessConstruction`: for every `ClassesInput`, a geometry `D`, generator bases
  `fG`, the three native compactifications, `DirectCountPremises` (parity of the positive
  counts of `D`, `S`, `T`: the only consequence of the analytic fields any consumer reads),
  `DirectSpecPremises` (boundary structure at `none`, disjoint-pair convention) and
  `DirectWitnessesAt`. No chart predicate occurs.

The universal-torus normalization, the completed closed--open map, the counted comparison
acceptance and the local PSS premises do not occur. The universal-torus pullback `T` occurs
only through its compactification and parity, which supply the hypotheses `hTdegree`,
`hTboundary` offered to the witness. The weaker premise `SourceOnlyWitnessConstruction` drops
these too (no compactification or parity of `T`, no torus hypotheses, no stable extraction);
`sourceOnlyWitnessConstruction_of_directWitnessConstruction` shows it is implied, and the
endpoint is proved from it.

These are conditional theorems: all remaining construction work is in the premises.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators

namespace JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

section Graph

variable (i : ClassesInput)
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

local instance directEndpointGroundModule
    (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K M :=
  Module.compHom M (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance directEndpointGroundTower
    (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-! ### The witness premise (with the universal-torus hypotheses) -/

/-- **Obligation (gates 5–6).** Source self-nonvanishing of the single category
`C := monotoneCategory S fS χ hdegree hboundary`, under the count hypotheses of the
original route. -/
@[expose] def DirectSelfNonzeroAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : V3.CountParity S fS)
    (hboundary : V3.WeightedBoundary S fS χ) (_hTdegree : V3.CountParity T fT)
    (_hTboundary : V3.RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (_hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    V4.SourceSelfNonzero (V3.monotoneCategory S fS χ hdegree hboundary)

/-- **Obligation (gate 8).** For every own-count functor of `C`: cohomological units of
the two twisted envelopes related by a unit-preserving homotopy, and torus split
generation of `C` for the source units. -/
@[expose] def DirectUnitGenerationAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : V3.CountParity S fS)
    (hboundary : V3.WeightedBoundary S fS χ) (_hTdegree : V3.CountParity T fT)
    (_hTboundary : V3.RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    let C := V3.monotoneCategory S fS χ hdegree hboundary
    ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR χR none some W hsquare X),
      V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
      ∃ (U : (twistedCategory C).CohomologicalUnits)
        (UB : (twistedCategory (MFCategory).toAInfinity).CohomologicalUnits),
        V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory (MFCategory).toAInfinity)
          (twistedFunctor C (MFCategory).toAInfinity F) U UB ∧
        V3.TorusSplitGenerates C U .torus

/-- **Obligation (gates 7/9).** For every own-count functor of `C`, its cohomology map
on the torus object is bijective. -/
@[expose] def DirectTorusBijectiveAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : V3.CountParity S fS)
    (hboundary : V3.WeightedBoundary S fS χ) (_hTdegree : V3.CountParity T fT)
    (_hTboundary : V3.RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    let C := V3.monotoneCategory S fS χ hdegree hboundary
    ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR χR none some W hsquare X),
      V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
      Function.Bijective (F.cohomologyMap .torus .torus)

/-- The three witness obligations for one input and one geometry. -/
@[expose] def DirectWitnessesAt : Prop :=
  DirectSelfNonzeroAt i D fG fR fS fT ∧ DirectUnitGenerationAt i D fG fR fS fT ∧
    DirectTorusBijectiveAt i D fG fR fS fT

/-! ### The source-only witness premise (no universal-torus hypotheses) -/

/-- `DirectSelfNonzeroAt` without the universal-torus hypotheses. -/
@[expose] def SourceOnlySelfNonzeroAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  ∀ (hdegree : V3.CountParity S fS) (hboundary : V3.WeightedBoundary S fS χ)
    (_hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    V4.SourceSelfNonzero (V3.monotoneCategory S fS χ hdegree hboundary)

/-- `DirectUnitGenerationAt` without the universal-torus hypotheses. -/
@[expose] def SourceOnlyUnitGenerationAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  ∀ (hdegree : V3.CountParity S fS) (hboundary : V3.WeightedBoundary S fS χ)
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    let C := V3.monotoneCategory S fS χ hdegree hboundary
    ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR χR none some W hsquare X),
      V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
      ∃ (U : (twistedCategory C).CohomologicalUnits)
        (UB : (twistedCategory (MFCategory).toAInfinity).CohomologicalUnits),
        V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory (MFCategory).toAInfinity)
          (twistedFunctor C (MFCategory).toAInfinity F) U UB ∧
        V3.TorusSplitGenerates C U .torus

/-- `DirectTorusBijectiveAt` without the universal-torus hypotheses. -/
@[expose] def SourceOnlyTorusBijectiveAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  ∀ (hdegree : V3.CountParity S fS) (hboundary : V3.WeightedBoundary S fS χ)
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    let C := V3.monotoneCategory S fS χ hdegree hboundary
    ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR χR none some W hsquare X),
      V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
      Function.Bijective (F.cohomologyMap .torus .torus)

/-- The three source-only witness obligations. -/
@[expose] def SourceOnlyWitnessesAt : Prop :=
  SourceOnlySelfNonzeroAt i D fG fR fS ∧ SourceOnlyUnitGenerationAt i D fG fR fS ∧
    SourceOnlyTorusBijectiveAt i D fG fR fS

/-! ### The intersection from the source-only witnesses -/

/-- **Intersection for one input.** The proof of `V4.intersection_of_graphCountPremises`
fed directly: the source parities, the count identities re-derived from them, the boundary
structure at `none` and the gluing of `D` and `S`, the own-count functor of
`V4.exists_ownCountFunctor_of_rootWeights`, the three witness obligations and the
disjoint-pair convention. Nothing about the universal torus is used. -/
theorem intersection_of_sourceOnlyWitnessesAt
    (hgD : V2.BubbleInclusiveGluing D (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (decoratedMaslov G i.cubic))
    (hgS : V2.BubbleInclusiveGluing (S) (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (pullbackSourceMaslov G i.cubic))
    (hC : SourceCountPremises G D fR fS) (hspec : DirectSpecPremises G D)
    (h : SourceOnlyWitnessesAt i D fG fR fS) :
    (i.graph.vertexConstraint ∩ Graph.edgeConstraint i.Edge).Nonempty := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  obtain ⟨hpar, hd⟩ := hC
  obtain ⟨hJU, hzero⟩ := hspec
  obtain ⟨hb, hs, hpos⟩ :=
    directSourceCountConclusions G i.cubic q i.vertexWeights βV βE D fG fR fS hpar hJU hgD hgS
  let C := V3.monotoneCategory S fS χ hd hb
  obtain ⟨hself, hunit, htorus⟩ := h
  obtain ⟨-, -, -, -, -, -, hpinned⟩ := coefficient_normalization G q βV βE
  obtain ⟨F, hobj, hcounts⟩ := V4.exists_ownCountFunctor_of_rootWeights G q βV βE
    (criticalLift G q) D fR fS (criticalRoots q) (baseWeight G q βV βE)
    (boundaryWinding G) χR hpinned hd hb W hs hpar hpos
  have hext : V4.ExactCountExtension C (MFCategory).toAInfinity F .torus :=
    hunit hd hb hs F hobj hcounts
  have hgen : Function.Bijective (F.cohomologyMap .torus .torus) :=
    htorus hd hb hs F hobj hcounts
  have hmirror := V4.completedComparison_of_exactCountExtension C (fun d ↦ (q d : K))
    (criticalRoots q) (criticalRoots_sq q) F .torus hext hgen
  obtain ⟨hV, hE⟩ := hself hd hb hs
  have hmixed := mixedCohomology_of_completedMirror C (fun d ↦ (q d : K)) hmirror
    .vertex .edge hV hE
  by_contra hn
  exact hn (intersection_of_nontrivial S fS χ hd hb .vertex .edge (hzero hn) hmixed)

/-- The universal-torus hypotheses of `DirectWitnessesAt` are supplied by the parity of the
universal pullback, the boundary structure at `none` and the gluing of the universal
pullback, so the source-only obligations follow. -/
theorem sourceOnlyWitnessesAt_of_directWitnessesAt (hTd : V3.CountParity T fT)
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart i.Edge)))
    (hgT : V2.BubbleInclusiveGluing (T) (fun _ ↦ V4.potentialProductStructure (Dart i.Edge))
      (fun _ ↦ decoratedMaslov G i.cubic none))
    (h : DirectWitnessesAt i D fG fR fS fT) : SourceOnlyWitnessesAt i D fG fR fS := by
  let := fG
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  have hTb := directTorusBoundary G i.cubic q i.vertexWeights βV βE D fG fT hJU hgT
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun hd hb hs ↦ h1 hd hb hTd hTb hs, fun hd hb hs ↦ h2 hd hb hTd hTb hs,
    fun hd hb hs ↦ h3 hd hb hTd hTb hs⟩

end Graph

/-! ### The constructions and the endpoint -/

/-- **The direct witness construction.** For every input, one geometry `D`, generator bases
`fG` and the three native compactifications, with the positive rigid finiteness of `D`, `S`
and `T` derived from the compactifications exactly as in
`FinalOrdinaryPearlWitnessConstruction`, such that the three count parities, the two
consumed specification facts and the three witness obligations hold. -/
@[expose] def DirectWitnessConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
      let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
      let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
      DirectCountPremises i.graph D fR fS fT ∧ DirectSpecPremises i.graph D ∧
        DirectWitnessesAt i D fG fR fS fT

/-- The weaker source-only construction: the consumed parts of the compactifications of `D`
and `S` only (no universal pullback, no stable extraction), the parities of `D` and `S`, and
the witness obligations without the universal-torus hypotheses. -/
@[expose] def SourceOnlyWitnessConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : SourceCompactifications i.graph i.cubic D),
      let fR := positiveRigidFiniteness_of_consumedCompactification D _ _ hN.1
      let fS := positiveRigidFiniteness_of_consumedCompactification _ _ _ hN.2
      SourceCountPremises i.graph D fR fS ∧ DirectSpecPremises i.graph D ∧
        SourceOnlyWitnessesAt i D fG fR fS

/-- The direct construction implies the source-only one: the universal-torus pullback is
used only to supply the hypotheses offered to the witness. -/
theorem sourceOnlyWitnessConstruction_of_directWitnessConstruction
    (h : DirectWitnessConstruction) : SourceOnlyWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hN, hC, hspec, hW⟩ := h i
  exact ⟨D, fG, sourceCompactifications_of_graph i.graph i.cubic D hN,
    sourceCountPremises_of_direct i.graph D _ _ _ hC, hspec,
    sourceOnlyWitnessesAt_of_directWitnessesAt i D fG _ _ _ hC.2.2 hspec.1
      (bubbleInclusive_of_nativeCompactification _ _ _ hN.2.2) hW⟩

/-- The unchanged Jain target from the source-only witnesses. -/
theorem jainFirstConjecture_of_sourceOnlyWitnesses (h : SourceOnlyWitnessConstruction) :
    JainFirstConjecture := by
  apply jainFirst_of_weightedSphereIntersection
  apply weightedSphereIntersection_of_small
  intro V E fV fE neE G hlo hc q he hq
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hq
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
  obtain ⟨D, fG, hN, hC, hspec, hW⟩ := h i
  exact intersection_of_sourceOnlyWitnessesAt i D fG _ _
    (bubbleInclusive_of_consumedCompactification D _ _ hN.1)
    (bubbleInclusive_of_consumedCompactification _ _ _ hN.2) hC hspec hW

/-- **The direct endpoint.** The unchanged Jain target from the direct witnesses. -/
theorem jainFirstConjecture_of_directWitnesses (h : DirectWitnessConstruction) :
    JainFirstConjecture :=
  jainFirstConjecture_of_sourceOnlyWitnesses
    (sourceOnlyWitnessConstruction_of_directWitnessConstruction h)

end JainFirst.Unconditional
