module

public import JainFirst.Unconditional.Final.OrdinaryLocalRetraction
public import JainFirst.PaperFaithful.FinalOrdinaryPearlWitness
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
# Final graph witnesses with the reduced local retraction premise

This is the route of `FinalOrdinaryPearlWitnessConstruction` with one change: the
local premise `Pearl.OrdinaryLocalPSSAcceptance` (full counted PSS acceptance into
both literal self complexes) is replaced by `Pearl.OrdinaryLocalPSSRetraction`
(counted forward/reverse maps and the counted pearl-side composite homotopy into
the same two literal self complexes).

Every nonlocal premise is the one of the existing route, on the same data: the
single geometry `D`, generator bases `fG`, the three native compactifications, the
analytic premises, the universal torus normalization, and the counted comparison
acceptance for every own-count functor of the same category `C`.

The torus normalization enters only through one named hypothesis, a predicate
`N : TorusNormalizationPremise` on the selected universal-torus data, together with
`N.Sound`: on that same data, `N` implies injectivity of the actual completed
CO-zero count `CO.completedGraphCOZero`. This is the only consequence the route
consumes from the torus normalization. The exported endpoint
`jainFirstConjecture_of_finalRetractionWitnesses` uses `koszulTorusPremise`, which is
`CO.UniversalTorusNormalization` unchanged. A revised normalization can be supplied
later by a new adapter proving its `Sound` field.

These are conditional theorems. All remaining construction work is in the premises.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped BigOperators

namespace JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

namespace Pearl

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ) (hqV : ∀ v, ∑ j, ((qV v j : K)⁻¹) = 0)
  (qE : Fin m → Kˣ)

/-- Nothing is lost: the existing full local premise implies the reduced one, with
the same local models, generator bases, counted families and character. -/
theorem ordinaryLocalPSSRetraction_of_acceptance
    (h : PaperFaithful.Pearl.OrdinaryLocalPSSAcceptance C w qV hqV qE) :
    OrdinaryLocalPSSRetraction C w qV hqV qE := by
  obtain ⟨TV, TE, hE, hV, hE'⟩ := h
  exact ⟨TV, TE, hE, PaperFaithful.Pearl.cappedCountedPSSRetraction_of_full w _ _ hV,
    PaperFaithful.Pearl.cappedCountedPSSRetraction_of_full w _ _ hE'⟩

end Pearl

/-- The shape of a universal-torus normalization premise. Its arguments are exactly the
selected data which the existing route quantifies before its torus normalization: the
geometry `D`, its generator finiteness, the universal-pullback finiteness, parity and
ring boundary, the poles, the marked-disc choices and the closed--open finiteness,
parity and boundary. The same data define the completed CO-zero count used by the
counted comparison acceptance. -/
abbrev TorusNormalizationPremise : Type 1 :=
  ∀ (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    (fG : ∀ X Y, Fintype (D.Generators X Y))
    (fT : V3.PositiveRigidFiniteness (CO.universalGeometry i.graph D)),
    letI := fG
    letI : ∀ X Y : Unit, Fintype ((CO.universalGeometry i.graph D).Generators X Y) :=
      fun _ _ ↦ fG none none
    ∀ (hTdegree : V3.CountParity (CO.universalGeometry i.graph D) fT)
      (hTboundary : V3.RingWeightedBoundary (CO.universalGeometry i.graph D) fT
        (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
      (pole : Dart i.Edge → UnitSphere)
      (PT : CO.DiscChoices (CO.universalGeometry i.graph D))
      (fCOT : CO.IncidenceFinite (CO.universalGeometry i.graph D) PT (CO.quantumIncidence pole))
      (_hCOTpar : CO.CountParity (CO.universalGeometry i.graph D) PT (CO.quantumIncidence pole)
        fCOT (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
      (_hCOTbdy : CO.ClosedOpenBoundary (CO.universalGeometry i.graph D) PT
        (CO.quantumIncidence pole) fCOT
        (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift)
        (CO.universalCategory i.graph i.weight i.vertexLift i.edgeLift D fT hTdegree hTboundary)
        ()),
      Prop

/-- The only consequence of the torus normalization consumed by the route: on the same
selected data, the actual completed CO-zero count is injective. Torus self-nonvanishing
is derived from it. -/
@[expose] def TorusNormalizationPremise.Sound (N : TorusNormalizationPremise) : Prop :=
  ∀ (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    (fG : ∀ X Y, Fintype (D.Generators X Y))
    (fT : V3.PositiveRigidFiniteness (CO.universalGeometry i.graph D)),
    letI := fG
    letI : ∀ X Y : Unit, Fintype ((CO.universalGeometry i.graph D).Generators X Y) :=
      fun _ _ ↦ fG none none
    ∀ (hTdegree : V3.CountParity (CO.universalGeometry i.graph D) fT)
      (hTboundary : V3.RingWeightedBoundary (CO.universalGeometry i.graph D) fT
        (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
      (pole : Dart i.Edge → UnitSphere)
      (PT : CO.DiscChoices (CO.universalGeometry i.graph D))
      (fCOT : CO.IncidenceFinite (CO.universalGeometry i.graph D) PT (CO.quantumIncidence pole))
      (hCOTpar : CO.CountParity (CO.universalGeometry i.graph D) PT (CO.quantumIncidence pole)
        fCOT (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
      (hCOTbdy : CO.ClosedOpenBoundary (CO.universalGeometry i.graph D) PT
        (CO.quantumIncidence pole) fCOT
        (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift)
        (CO.universalCategory i.graph i.weight i.vertexLift i.edgeLift D fT hTdegree hTboundary)
        ()),
      N i D fG fT hTdegree hTboundary pole PT fCOT hCOTpar hCOTbdy →
        Function.Injective (CO.completedGraphCOZero i.graph i.weight i.vertexLift i.edgeLift
          D pole fT hTdegree hTboundary PT fCOT hCOTpar hCOTbdy)

/-- The existing torus premise of `FinalOrdinaryPearlWitnessesAt`, unchanged:
the fixed Koszul/divisor normalization `CO.UniversalTorusNormalization` (C06/C35). -/
@[expose] def koszulTorusPremise : TorusNormalizationPremise :=
  fun i D fG fT ↦
    letI := fG
    fun hTdegree hTboundary pole PT fCOT hCOTpar hCOTbdy ↦
      CO.UniversalTorusNormalization i.graph i.weight i.vertexLift i.edgeLift D pole fT
        hTdegree hTboundary PT fCOT hCOTpar hCOTbdy

/-- The existing Koszul normalization supplies the consumed consequence, through the
checked bijectivity theorem for the actual completed CO-zero count. -/
theorem koszulTorusPremise_sound : koszulTorusPremise.Sound := by
  intro i D fG fT hTdegree hTboundary pole PT fCOT hCOTpar hCOTbdy h
  exact (CO.completedGraphCOZero_bijective_of_Koszul_normalization i.graph i.weight
    i.vertexLift i.edgeLift D pole fT hTdegree hTboundary PT fCOT hCOTpar hCOTbdy h).injective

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

/-- `FinalOrdinaryPearlWitnessesAt` with the reduced local retraction premise and the
torus normalization named by `N`. The torus and comparison clauses are those of the
existing route, on the same `D`, bases, pullbacks, character and category `C`. -/
@[expose] def FinalRetractionWitnessesAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : V3.CountParity S fS)
    (hboundary : V3.WeightedBoundary S fS χ) (hTdegree : V3.CountParity T fT)
    (hTboundary : V3.RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W),
    let C := V3.monotoneCategory S fS χ hdegree hboundary
    ∃ (pole : Dart i.Edge → UnitSphere) (PT : CO.DiscChoices T)
      (fCOT : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hCOTpar : CO.CountParity T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE))
      (hCOTbdy : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE)
        (CO.universalCategory G q βV βE D fT hTdegree hTboundary) ()),
      N i D fG fT hTdegree hTboundary pole PT fCOT hCOTpar hCOTbdy ∧
      (∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
        (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR χR none some W hsquare X),
        V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
        CountedComparisonAcceptance S (CO.quantumIncidence pole) ∅ χ C .torus (MFCategory) F
          (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
            PT fCOT hCOTpar hCOTbdy)) ∧
      Pearl.OrdinaryLocalPSSRetraction C χ
        (vertexWeights G i.cubic q) (vertexWeights_inverse_sum G i.cubic q i.vertexWeights)
        (fun e : Fin (Fintype.card i.Edge) ↦ q ((Fintype.equivFin i.Edge).symm e, false))

/-- The reduced witnesses give the existing V4 premises. The proof is that of
`graphCountPremises_of_finalOrdinaryPearlWitnessesAt`, with self-nonvanishing taken from
the counted retractions and CO injectivity from `N.Sound`. -/
theorem graphCountPremises_of_finalRetractionWitnessesAt (hN : N.Sound)
    (hA : AnalyticPremises G D) (hg : NativeGluingPremises G i.cubic D)
    (h : FinalRetractionWitnessesAt N i D fG fR fS fT) :
    V4.GraphCountPremises G q βV βE D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨hpar, hd, hb, htd, htb, hs, hpos⟩ :=
    nativeCountConclusions_of_gluing G i.cubic q i.vertexWeights βV βE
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

/-- Nothing is lost: the existing ordinary witnesses give the reduced witnesses with the
unchanged Koszul torus normalization and the same nonlocal data. -/
theorem finalRetractionWitnessesAt_of_finalOrdinaryPearlWitnessesAt
    (h : FinalOrdinaryPearlWitnessesAt i D fG fR fS fT) :
    FinalRetractionWitnessesAt koszulTorusPremise i D fG fR fS fT := by
  intro hd hb htd htb hs
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, hlocal⟩ := h hd hb htd htb hs
  exact ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare,
    Pearl.ordinaryLocalPSSRetraction_of_acceptance _ _ _ _ _ hlocal⟩

end Graph

/-- `FinalOrdinaryPearlWitnessConstruction` with the reduced local premise and the
torus normalization named by `N`. The same single native compactification witness
supplies every positive count and gluing premise. -/
@[expose] def FinalRetractionWitnessConstruction (N : TorusNormalizationPremise) : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      AnalyticPremises i.graph D ∧
      FinalRetractionWitnessesAt N i D fG
        (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

/-- Nothing is lost at the construction level either. -/
theorem finalRetractionWitnessConstruction_of_finalOrdinaryPearlWitnessConstruction
    (h : FinalOrdinaryPearlWitnessConstruction) :
    FinalRetractionWitnessConstruction koszulTorusPremise := by
  intro i
  obtain ⟨D, fG, hN, hA, hL⟩ := h i
  exact ⟨D, fG, hN, hA, finalRetractionWitnessesAt_of_finalOrdinaryPearlWitnessesAt i D fG _ _ _ hL⟩

/-- The reduced-local witnesses and a sound torus premise give the V4 count-level
construction for every graph input. -/
theorem countLevelConstruction_of_finalRetractionWitnesses (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalRetractionWitnessConstruction N) : V4.CountLevelConstruction := by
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
  exact ⟨D, fG, fR, fS, fT, graphCountPremises_of_finalRetractionWitnessesAt N i D fG fR fS fT
    hN hA (nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hC) hL⟩

/-- The unchanged Jain target from the reduced-local witnesses and any torus premise
whose consumed consequence is proved. -/
theorem jainFirstConjecture_of_finalRetractionWitnesses_of_sound (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalRetractionWitnessConstruction N) : JainFirstConjecture :=
  jainFirstConjecture_of_openChordConstruction
    (countLevelConstruction_of_finalRetractionWitnesses N hN h)

/-- The unchanged Jain target follows conditionally from the reduced-local witnesses
with the existing Koszul torus normalization and all existing nonlocal premises. -/
theorem jainFirstConjecture_of_finalRetractionWitnesses
    (h : FinalRetractionWitnessConstruction koszulTorusPremise) : JainFirstConjecture :=
  jainFirstConjecture_of_finalRetractionWitnesses_of_sound koszulTorusPremise
    koszulTorusPremise_sound h

end JainFirst.Unconditional
