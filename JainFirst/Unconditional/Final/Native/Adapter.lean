module

public import JainFirst.Unconditional.Final.Native.Witness
public import JainFirst.Unconditional.Final.DirectEndpoint
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The checked adapter of the corrected final interface

`jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses`: the corrected interface
`FinalNativeOrdinaryPearlWitnessConstruction` implies the unchanged `JainFirstConjecture`, through
the direct endpoint (`Final/DirectEndpoint.lean: jainFirstConjecture_of_directWitnesses`).

* `directCountPremises_of_finalNativeGate2`: the three count parities (`D`, `S`, `T`) from the
  native analysis on `D` (unary law from same-chart pair parity and unary realization, stable law
  from the realized covering polygon charts; `Chart.directCountParities_of_orbitLaws`).
* `directSpecPremises_of_finalNativeSpec`: the boundary structure at `none` and the disjoint-pair
  convention.
* `comparisonOutputs_of_finalNative`: for every own-count functor, the unit-preserving homotopy,
  torus split generation and torus bijectivity, from `countedComparisonAcceptance_of_final`,
  `CO2.completedGraphCOZero_bijective_of_Koszul_comparison` and
  `comparison_of_countedAcceptance`.
* `directWitnessesAt_of_finalNative`: with `Pearl.sourceSelfNonzero_of_ordinaryLocalPSS`.

The adapter does not consume the relative index contract, the algebra compatibility, the pair
index parity acceptance, the disc endpoint and coherent regularity acceptances, the analyses on
`S` and `T`, `V4.PerturbationCoherence`, the other boundary structures, `smith`/`special`
fixity or the universal-torus algebra; these are retained fields of the published argument (see
`research/agents/final_wrapper/STATE.md`). No native chart is asserted to satisfy the old
`V4.OperatorChart.Realizes`.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators Classical

namespace JainFirst.Unconditional.Final.Native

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

/-- The three count parities of `D` and its literal pullbacks from the native analysis of `D`. -/
theorem directCountPremises_of_finalNativeGate2 (h : FinalNativeGate2 i D) :
    DirectCountPremises G D fR fS fT := by
  obtain ⟨branes, hform, δ, flow, gap, hD, -, -⟩ := h
  exact Polygon.Chart.directCountParities_of_orbitLaws D
    (unaryOrbitLaw_of_nativeAnalysisAt hD) (stableOrbitLaw_of_nativeAnalysisAt hD)
    (some : V2.Label → Option V2.Label) (fun _ : Unit ↦ (none : Option V2.Label)) fR fS fT

/-- The two consumed specification facts. -/
theorem directSpecPremises_of_finalNativeSpec (h : FinalNativeSpec i D) :
    DirectSpecPremises G D :=
  ⟨h.2.1 none, h.2.2⟩

/-- **The comparison outputs for every own-count functor** (Gates 7–10 through the existing
counted assembly). -/
theorem comparisonOutputs_of_finalNative (h : FinalNativeOrdinaryPearlWitnessesAt i D fG fR fS fT) :
    letI := fG
    letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
    letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
    ∀ (hdegree : CountParity S fS)
      (hboundary : WeightedBoundary S fS χ) (_hTdegree : CountParity T fT)
      (_hTboundary : RingWeightedBoundary T fT (CO.universalWeight G q βV βE))
      (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR χR none (some X) W),
      let C := monotoneCategory S fS χ hdegree hboundary
      ∀ (F : C.ParityFunctor (MFCategory).toAInfinity)
        (hobj : ∀ X, F.obj X = ownMixedObjects D fR χR none some W hsquare X),
        V4.OwnCountFunctor D fR χR none some W hsquare C F hobj →
        ∃ (U : (twistedCategory C).CohomologicalUnits)
          (UB : (twistedCategory (MFCategory).toAInfinity).CohomologicalUnits),
          V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory (MFCategory).toAInfinity)
            (twistedFunctor C (MFCategory).toAInfinity F) U UB ∧
          TorusSplitGenerates C U .torus ∧ Function.Bijective (F.cohomologyMap .torus .torus) := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  intro hd hb htd htb hs C F hobj hcounts
  obtain ⟨⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hcomp, -, smith, special, hF⟩, -⟩ :=
    h hd hb htd htb hs
  obtain ⟨d, -, -, hc, hsmith, hspecial, hadapt⟩ := hF F hobj hcounts
  have hacc := countedComparisonAcceptance_of_final (S) (CO.quantumIncidence pole) ∅ χ
    C .torus MFCategory F
    (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
    (CO2.countedHochschildSquare (S) .torus C) (Fintype.card (Dart i.Edge)) d W 0 hc
    (finalIncidencePairing K (Dart i.Edge)) ⟨hsmith, hspecial⟩ hadapt
  have hinj := (CO2.completedGraphCOZero_bijective_of_Koszul_comparison G q βV βE D pole fT
    htd htb PT fCOT hCOTpar hCOTbdy hcomp).injective
  exact comparison_of_countedAcceptance (S) (CO.quantumIncidence pole) ∅ χ C .torus MFCategory F
    (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy) hinj hacc

/-- **The direct witnesses from the corrected witnesses.** -/
theorem directWitnessesAt_of_finalNative (h : FinalNativeOrdinaryPearlWitnessesAt i D fG fR fS fT) :
    DirectWitnessesAt i D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  refine ⟨?_, ?_, ?_⟩
  · intro hd hb htd htb hs
    exact Pearl.sourceSelfNonzero_of_ordinaryLocalPSS _ χ _ _ _ (h hd hb htd htb hs).2
  · intro hd hb htd htb hs C F hobj hcounts
    obtain ⟨U, UB, hU, hgen, -⟩ :=
      comparisonOutputs_of_finalNative i D fG fR fS fT h hd hb htd htb hs F hobj hcounts
    exact ⟨U, UB, hU, hgen⟩
  · intro hd hb htd htb hs C F hobj hcounts
    obtain ⟨-, -, -, -, hbij⟩ :=
      comparisonOutputs_of_finalNative i D fG fR fS fT h hd hb htd htb hs F hobj hcounts
    exact hbij

end Graph

/-- **The corrected interface gives the direct witness construction.** -/
theorem directWitnessConstruction_of_finalNative
    (h : FinalNativeOrdinaryPearlWitnessConstruction) : DirectWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hN, hA, hspec, hW⟩ := h i
  exact ⟨D, fG, hN, directCountPremises_of_finalNativeGate2 i D _ _ _ hA,
    directSpecPremises_of_finalNativeSpec i D hspec,
    directWitnessesAt_of_finalNative i D fG _ _ _ hW⟩

/-- **The adapter of the corrected final interface.** The unchanged Jain target follows from
`FinalNativeOrdinaryPearlWitnessConstruction`. Conditional: all construction work is in the
premise. -/
theorem jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses
    (h : FinalNativeOrdinaryPearlWitnessConstruction) : JainFirstConjecture :=
  jainFirstConjecture_of_directWitnesses (directWitnessConstruction_of_finalNative h)

end JainFirst.Unconditional.Final.Native
