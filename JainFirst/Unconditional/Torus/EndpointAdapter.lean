module

public import JainFirst.PaperFaithful.RootNative
public import JainFirst.PaperFaithful.ClassesAssembly
public import JainFirst.PaperFaithful.Pearl.GraphUnaryPearlPSS
public import JainFirst.PaperFaithful.FinalOrdinaryPearlWitness
public import JainFirst.Unconditional.Torus.KoszulRetraction
import all JainFirst.PaperFaithful.FinalOrdinaryPearlWitness
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring

/-!
# The ordinary-pearl endpoint with the consumer-minimal C06/C35 premise

`FinalOrdinaryPearlWitnessesAt` uses `CO.UniversalTorusNormalization` only through
injectivity of the actual completed closed--open count and universal torus self
nonvanishing. This module restates the same witness predicate with that clause replaced
by `UniversalTorusKoszulRetraction`, on the same `D`, bases, weights and counts, and with
every other clause literally unchanged. It proves:

* the old predicate implies the new one;
* the new predicate gives exactly the same `V4.GraphCountPremises`;
* the corresponding construction implies the unchanged `JainFirstConjecture`.

This is a checked adapter for the coordinator, not a construction of any witness.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators

namespace JainFirst.Unconditional.Torus
open JainFirst.PaperFaithful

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
  (fR : PositiveRigidFiniteness D)
  (fS : PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))
  (fT : PositiveRigidFiniteness (CO.universalGeometry i.graph D))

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

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K N :=
  Module.compHom N (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The ordinary local acceptance and the unchanged nonlocal counted acceptances,
all for the single category determined by the native count data. -/
@[expose] def FinalOrdinaryPearlWitnessesAtRetraction : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : CountParity S fS)
    (hboundary : WeightedBoundary S fS χ) (hTdegree : CountParity T fT)
    (hTboundary : RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR χR none (some X) W),
    let C := monotoneCategory S fS χ hdegree hboundary
    ∃ (pole : Dart i.Edge → UnitSphere) (PT : CO.DiscChoices T)
      (fCOT : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hCOTpar : CO.CountParity T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE))
      (hCOTbdy : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE)
        (CO.universalCategory G q βV βE D fT hTdegree hTboundary) ()),
      UniversalTorusKoszulRetraction G q βV βE D pole fT
        hTdegree hTboundary PT fCOT hCOTpar hCOTbdy ∧
      (∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
        (hobj : ∀ X, F.obj X = ownMixedObjects D fR χR none some W hsquare X),
        V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
        CountedComparisonAcceptance S (CO.quantumIncidence pole) ∅ χ C .torus (MFCategory) F
          (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
            PT fCOT hCOTpar hCOTbdy)) ∧
      Pearl.OrdinaryLocalPSSAcceptance C χ
        (vertexWeights G i.cubic q) (vertexWeights_inverse_sum G i.cubic q i.vertexWeights)
        (fun e : Fin (Fintype.card i.Edge) ↦ q ((Fintype.equivFin i.Edge).symm e, false))

/-- The fixed ordinary local witnesses give precisely the existing V4 premises via
the actual finite generator bases, native boundary counts, own-count functor, and
nonlocal counted comparisons. -/
theorem graphCountPremises_of_finalOrdinaryPearlWitnessesAtRetraction
    (hA : AnalyticPremises G D) (hg : NativeGluingPremises G i.cubic D)
    (h : FinalOrdinaryPearlWitnessesAtRetraction i D fG fR fS fT) :
    V4.GraphCountPremises G q βV βE D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨hpar, hd, hb, htd, htb, hs, hpos⟩ :=
    nativeCountConclusions_of_gluing G i.cubic q i.vertexWeights βV βE
      D fG fR fS fT hA hg
  let C := monotoneCategory S fS χ hd hb
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, hlocal⟩ :=
    h hd hb htd htb hs
  have hSelf : V4.SourceSelfNonzero C :=
    Pearl.sourceSelfNonzero_of_ordinaryLocalPSS C χ _ _ _ hlocal
  have hTnonzero := universalTorusSelfNonzero_of_koszulRetraction
    G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy hnorm
  have hco := completedGraphCOZero_injective_of_koszulRetraction
    G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy hnorm
  obtain ⟨hω, hν, hperiod, hU, hcritical, hbase, hpinned⟩ := coefficient_normalization G q βV βE
  let φ := incidentEnumeration G i.cubic
  obtain ⟨A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, hJV, hJE, hJT, hJU, hzero⟩ := hA
  have hpot := graph_vertexEdgePotentials_zero G φ q βV βE D hJV hJE i.vertexWeights
  obtain ⟨hcriticalPotential, hpotential⟩ := torus_potentials_product G q βV βE D hJT hJU
  obtain ⟨F, hobj, hcounts⟩ := V4.exists_ownCountFunctor_of_rootWeights G q βV βE
    (criticalLift G q) D fR fS (criticalRoots q) (baseWeight G q βV βE)
    (boundaryWinding G) χR hpinned hd hb W hs hpar hpos
  obtain ⟨U, UTarget, hunit, hgen, hTor⟩ :=
    comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ C .torus (MFCategory) F
      (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
      hco (hcompare F hobj hcounts)
  exact ⟨A, AS, AT, hcoh, hreal, hreg, hindex,
    hrealS, hregS, hindexS, hrealT, hregT, hindexT, φ, hpot,
    criticalLift G q, universalLift q, torusCoordinates (E := i.Edge), TorusCoordinates_holds,
    false, windingCocycle (E := i.Edge), boundaryWinding G, hperiod, hω, hν, hU, hpar,
    hd, hb, criticalRoots q, criticalRoots_sq q, baseWeight G q βV βE,
    χR, hbase, hpinned, hcritical, htd, htb, V4.potentialProductStructure (Dart i.Edge),
    torus_product_fibres_finite (E := i.Edge), hTnonzero, hJU, hcriticalPotential, hpotential,
    hs, F, hobj, hcounts, ⟨U, UTarget, hunit, hgen⟩, hTor, hSelf, hzero⟩

/-- The unchanged ordinary-pearl witness predicate implies the one with the
consumer-minimal torus premise; every other clause is passed through unchanged. -/
theorem finalOrdinaryPearlWitnessesAtRetraction_of_finalOrdinaryPearlWitnessesAt
    (h : FinalOrdinaryPearlWitnessesAt i D fG fR fS fT) :
    FinalOrdinaryPearlWitnessesAtRetraction i D fG fR fS fT := by
  let := fG
  intro hd hb htd htb hs
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, hlocal⟩ := h hd hb htd htb hs
  exact ⟨pole, PT, fCOT, hCOTpar, hCOTbdy,
    koszulRetraction_of_normalization G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy hnorm,
    hcompare, hlocal⟩

end Graph

/-- The construction of `FinalOrdinaryPearlWitnessConstruction` with the consumer-minimal
torus premise in place of `CO.UniversalTorusNormalization`. -/
@[expose] def FinalOrdinaryPearlRetractionConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      AnalyticPremises i.graph D ∧
      FinalOrdinaryPearlWitnessesAtRetraction i D fG
        (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

/-- The existing construction implies the revised one. -/
theorem finalOrdinaryPearlRetractionConstruction_of_finalOrdinaryPearlWitnesses
    (h : FinalOrdinaryPearlWitnessConstruction) : FinalOrdinaryPearlRetractionConstruction := by
  intro i
  obtain ⟨D, fG, hN, hA, hL⟩ := h i
  exact ⟨D, fG, hN, hA,
    finalOrdinaryPearlWitnessesAtRetraction_of_finalOrdinaryPearlWitnessesAt i D fG _ _ _ hL⟩

theorem countLevelConstruction_of_finalOrdinaryPearlRetraction
    (h : FinalOrdinaryPearlRetractionConstruction) : V4.CountLevelConstruction := by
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
  obtain ⟨D, fG, hN, hA, hL⟩ := h i
  let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
  let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
  let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
  exact ⟨D, fG, fR, fS, fT,
    graphCountPremises_of_finalOrdinaryPearlWitnessesAtRetraction i D fG fR fS fT
      hA (nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hN) hL⟩

/-- The unchanged Jain target follows conditionally from the revised construction. -/
theorem jainFirstConjecture_of_finalOrdinaryPearlRetraction
    (h : FinalOrdinaryPearlRetractionConstruction) : JainFirstConjecture :=
  jainFirstConjecture_of_openChordConstruction
    (countLevelConstruction_of_finalOrdinaryPearlRetraction h)

end JainFirst.Unconditional.Torus
