module

public import JainFirst.Unconditional.Final.Native.NativeAnalysis
public import JainFirst.PaperFaithful.FinalGraph
public import JainFirst.PaperFaithful.FinalOrdinaryPearlWitness
public import JainFirst.PaperFaithful.CO2.GraphComparison
public import JainFirst.Floer.V4.Coherence
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The corrected final interface: `FinalNativeOrdinaryPearlWitnessConstruction`

The acceptance target of the campaign (CORRECTED_PLAN §3; consult 014). It replaces
`PaperFaithful.FinalOrdinaryPearlWitnessConstruction`, whose `AnalyticPremises` carries the
defective chart predicate `V4.OperatorChart.Realizes`, by the native sliced-chart analysis of
`Final/Native/NativeAnalysis.lean`, and it states what the published proof constructs on the
literal selected objects: one geometry `D`, its literal source and universal-torus pullbacks
`S`, `T`, their finite generator bases, all three native compactifications, the native analysis
with its relative integer index, the universal-torus comparison with its algebra compatibility
(Smith Proposition C.7), the fixed Smith source and special pearl data with all comparison
fields, and the ordinary local PSS acceptance. The original five count binders, characters and
arbitrary lifts (`∀ i : ClassesInput`) are kept.

Source: manuscript `gp2_2_s2_flows_paper/s2_flows_bridgeless_graphs.tex` §3.2 (lines 645–769),
§4 (lines 930–1069), §5 (lines 1128–1144); the per-field sources are in the docstrings.

* `CompletedCOAlgebraCompatibility` (**NEW**): the actual completed length-zero CO count, read
  through the fixed quantum presentation, sends `1` to a two-sided cohomological unit and products
  to `μ²`-products in `HF(T, T)` (Smith Proposition C.7, the algebra part).
* `FinalNativeGate2`: the native analysis on `D`, `S`, `T` for one coherent choice.
* `FinalNativeSpec`: `V4.PerturbationCoherence D`, product boundary structure at every label,
  the disjoint-pair Hamiltonian convention.
* `FinalNativeOrdinaryPearlWitnessesAt`, `FinalNativeOrdinaryPearlWitnessConstruction`.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open scoped BigOperators Classical

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

section Algebra

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance algebraUniversalGenerators :
    ∀ X Y : Unit, Fintype ((CO.universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (CO.universalGeometry G D))
  (hT : V3.CountParity (CO.universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (CO.universalGeometry G D) fT (CO.universalWeight G q βV βE))
  (PT : CO.DiscChoices (CO.universalGeometry G D))
  (fCOT : CO.IncidenceFinite (CO.universalGeometry G D) PT (CO.quantumIncidence pole))
  (hCOTpar : CO.CountParity (CO.universalGeometry G D) PT (CO.quantumIncidence pole) fCOT
    (CO.universalWeight G q βV βE))
  (hCOTbdy : CO.ClosedOpenBoundary (CO.universalGeometry G D) PT (CO.quantumIncidence pole) fCOT
    (CO.universalWeight G q βV βE) (CO.universalCategory G q βV βE D fT hT hbT) ())

local notation "Rhat" => EquatorJacobian.Completion (criticalRoots q)
local notation "CT" => CO.universalCategory G q βV βE D fT hT hbT
local notation "qK" => (fun i ↦ (q i : K))

local instance algebraGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance algebraGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The actual completed length-zero CO count of the universal torus, read on the polynomial
quantum presentation `QH((S²)^N)^tw = K[x_i]/(x_i² − q_i)` through the fixed incidence basis
`CO2.quantumPresentation` (products of point classes ↦ incidence cells). -/
@[expose] def presentedCompletedCO :
    SphereQuantumPresentation qK →ₗ[K] (CT).HomCohomology () () :=
  CO.completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy ∘ₗ
    (CO2.quantumPresentation qK).toLinearMap

/-- **NEW (Gate 7): completed-CO algebra compatibility.** Smith, *Floer cohomology of
Lagrangian tori and the closed–open map*, Proposition C.7 (with Remark 1.16(iii), the ambient
twisting): the closed–open map is an algebra homomorphism onto `HF(T, T)`. On the actual counted
map: the image of `1` is a two-sided unit for the cohomological composition
`AInfinityCategory.cohomologyComp` of the actual universal-torus category, and the map takes
products in the twisted quantum algebra to compositions. Manuscript §3.2, lines 681–707
(normalization `x_i ↦ z_i`, `Jac(W) = S/(z_i² − q_i)`). -/
@[expose] def CompletedCOAlgebraCompatibility : Prop :=
  let Φ := presentedCompletedCO G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
  (∀ y, (CT).cohomologyComp () () () (Φ 1) y = y ∧ (CT).cohomologyComp () () () y (Φ 1) = y) ∧
    ∀ a b, Φ (a * b) = (CT).cohomologyComp () () () (Φ a) (Φ b)

end Algebra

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
local notation "Rhat" => EquatorJacobian.Completion (criticalRoots i.weight)
local notation "MFCategory" => MatrixFactorization.dgCategoryOver (K := K) (w := W)
local notation "QB" => (MatrixFactorization.dgQuiver (completedPotential i.weight)).restrictScalars
  (K := K)
local notation "J₀" => V4.potentialProductStructure (Dart i.Edge)
local notation "Mod" => Floer.sphereProductModel (Dart i.Edge)
local notation "Amb" => Dart i.Edge → UnitSphere

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K N :=
  Module.compHom N (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- **Gate 2 on `D`, `S`, `T`.** One coherent admissible choice of branes, weight `δ`, flows and
chord gaps on `D`, read literally on the source pullback (labels `some a`) and the universal
pullback (label `none`), with `NativeAnalysisAt` (pair regularity and parity, same-chart pair
parity, unary realization, realized covering polygon charts at exponent `4` with the relative
integer index contract, disc endpoint evaluation, coherent all-index regularity) on each of the
three geometries, with the fixed product structure `J₀` and the fixed Maslov functions of
`GraphNativeCompactifications`. Source: Seidel (8.15)–(8.18), (11.9), Lemmas 9.2–9.5, 11.7,
11.11, (12.2)–(12.3), §9k; manuscript §3.2, lines 722–750. -/
@[expose] def FinalNativeGate2 : Prop :=
  ∃ (branes : Option V2.Label → BraneData Mod Amb)
    (hform : (sphereProductForm (Dart i.Edge)).IsNondegenerate) (δ : ℝ)
    (flow : Option V2.Label → Option V2.Label → ℝ → Amb → Amb)
    (gap : ∀ a b, D.Generators a b → ℝ),
    NativeAnalysisAt D (fun _ ↦ J₀) (decoratedMaslov G i.cubic) branes hform δ flow gap ∧
    NativeAnalysisAt (S) (fun _ ↦ J₀) (pullbackSourceMaslov G i.cubic)
      (fun a ↦ branes (some a)) hform δ (fun a b ↦ flow (some a) (some b))
      (fun a b ↦ gap (some a) (some b)) ∧
    NativeAnalysisAt (T) (fun _ ↦ J₀) (fun _ ↦ decoratedMaslov G i.cubic none)
      (fun _ ↦ branes none) hform δ (fun _ _ ↦ flow none none) (fun _ _ ↦ gap none none)

/-- **Gate 2 specification facts.** `V4.PerturbationCoherence D` (Seidel Lemmas 9.2, 9.3, 9.5,
consistent ends and perturbations), the product boundary structure `J₀` at every free node on
every label (manuscript §3.2: the product almost complex structure on the boundary), and the
disjoint-pair Hamiltonian convention (manuscript §5, the final intersection step). -/
@[expose] def FinalNativeSpec : Prop :=
  V4.PerturbationCoherence D ∧ (∀ X, V4.BoundaryStructureAt D X J₀) ∧
    V4.DisjointPairHamiltonian G D

/-- **The corrected witnesses at one geometry.** Under the five original count binders (source
parity and boundary, universal-torus parity and ring boundary, mixed scalar squares) and for the
single category `C := monotoneCategory S fS χ hdegree hboundary`:

* (Gate 7) poles, universal marked-disc choices, finite incidence fibres, parity and closed–open
  boundary on `T`; `CO2.UniversalTorusComparison` on that tuple (Smith Propositions C.3, C.7:
  quasi-isomorphic Koszul comparison and the actual incidence equation); the algebra
  compatibility `CompletedCOAlgebraCompatibility` (C.7);
* (Gates 8–10) a fixed Smith source datum `smith` and a fixed special pearl datum `special`,
  chosen before the functor; for every own-count functor `F` a `FinalComparisonData` with the
  parameters of `FinalGraphData.comparison` (`n = |Dart E|`, `W = completedPotential q`, critical
  value `0`, `countedHochschildSquare`, `finalIncidencePairing`), source `smith`, special datum the
  target cast of `special`, and `FinalComparisonConstructed`, `FinalSmithCAssertion` (Smith
  Theorem C), `FinalSpecialAssertion` (Smith Corollary 7.2), `FinalComparisonAdaptation`;
* (Gates 5–6) `Pearl.OrdinaryLocalPSSAcceptance` with the existing weights into the literal
  vertex/edge self complexes of `C`. -/
@[expose] def FinalNativeOrdinaryPearlWitnessesAt : Prop :=
  letI := fG
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hdegree : CountParity S fS)
    (hboundary : WeightedBoundary S fS χ) (hTdegree : CountParity T fT)
    (hTboundary : RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR χR none (some X) W),
    let C := monotoneCategory S fS χ hdegree hboundary
    (∃ (pole : Dart i.Edge → UnitSphere) (PT : CO.DiscChoices T)
      (fCOT : CO.IncidenceFinite T PT (CO.quantumIncidence pole))
      (hCOTpar : CO.CountParity T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE))
      (hCOTbdy : CO.ClosedOpenBoundary T PT (CO.quantumIncidence pole) fCOT
        (CO.universalWeight G q βV βE)
        (CO.universalCategory G q βV βE D fT hTdegree hTboundary) ()),
      CO2.UniversalTorusComparison G q βV βE D pole fT hTdegree hTboundary
        PT fCOT hCOTpar hCOTbdy ∧
      CompletedCOAlgebraCompatibility G q βV βE D pole fT hTdegree hTboundary
        PT fCOT hCOTpar hCOTbdy ∧
      ∃ (smith : FinalSmithSourceData K)
        (special : SpecialPearlData K Rhat (Fintype.card (Dart i.Edge))
          ((S).Generators .torus .torus →₀ K)
          ((QB).hom (ownMixedObjects D fR χR none some W hsquare V2.Label.torus)
            (ownMixedObjects D fR χR none some W hsquare V2.Label.torus))),
        ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
          (hobj : ∀ X, F.obj X = ownMixedObjects D fR χR none some W hsquare X),
          V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
          ∃ d : FinalComparisonData (k := K) (R := Rhat)
              (Qhat := (CO.universalCategory G q βV βE D fT hTdegree hTboundary).HomCohomology
                () ()) (S) C .torus MFCategory F
              (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge))
              (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
                PT fCOT hCOTpar hCOTbdy),
            d.source = smith ∧
            d.special = castSpecialPearlTarget QB (hobj .torus).symm special ∧
            ∃ hc : FinalComparisonConstructed (S) (CO.quantumIncidence pole) C .torus
                MFCategory F
                (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
                  PT fCOT hCOTpar hCOTbdy)
                (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge)) d W 0,
              FinalSmithCAssertion (S) C .torus MFCategory F
                (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
                  PT fCOT hCOTpar hCOTbdy)
                (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge)) d ∧
              FinalSpecialAssertion (S) (CO.quantumIncidence pole) C .torus MFCategory F
                (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
                  PT fCOT hCOTpar hCOTbdy)
                (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge)) d W 0
                hc ∧
              FinalComparisonAdaptation (S) (CO.quantumIncidence pole) ∅ χ C .torus MFCategory F
                (CO.completedGraphCOZero G q βV βE D pole fT hTdegree hTboundary
                  PT fCOT hCOTpar hCOTbdy)
                (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge)) d W 0 hc
                (finalIncidencePairing K (Dart i.Edge))) ∧
    Pearl.OrdinaryLocalPSSAcceptance C χ
      (vertexWeights G i.cubic q) (vertexWeights_inverse_sum G i.cubic q i.vertexWeights)
      (fun e : Fin (Fintype.card i.Edge) ↦ q ((Fintype.equivFin i.Edge).symm e, false))

end Graph

/-- **The corrected final interface (acceptance target of the campaign).** For every input
(graph, weights, arbitrary vertex and edge lifts): one geometry `D`, finite generator bases, the
three native compactifications of `D`, `S`, `T` (Gates 3–4, with full stable extraction), the
native Gate 2 analysis on `D`, `S`, `T`, the Gate 2 specification facts, and the corrected
witnesses, with positive rigid finiteness of `D`, `S`, `T` read from the compactifications. No
chart predicate of the V4 interface occurs. -/
@[expose] def FinalNativeOrdinaryPearlWitnessConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      FinalNativeGate2 i D ∧ FinalNativeSpec i D ∧
      FinalNativeOrdinaryPearlWitnessesAt i D fG
        (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

end JainFirst.Unconditional.Final.Native
