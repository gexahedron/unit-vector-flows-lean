module

public import JainFirst.Unconditional.Final.DirectEndpoint
public import JainFirst.Unconditional.Final.RetractionWitness
public import JainFirst.Unconditional.Torus.EndpointAdapter
import all JainFirst.Unconditional.Final.DirectEndpoint
import all JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.Unconditional.Final.RetractionWitness
import all JainFirst.Unconditional.Final.InteriorAnalyticPremises
import all JainFirst.Unconditional.Torus.EndpointAdapter
import all JainFirst.Unconditional.Torus.KoszulRetraction
import all JainFirst.PaperFaithful.FinalOrdinaryPearlWitness
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring

/-!
# Nothing is lost: the existing constructions imply the direct one

Each existing conditional construction implies `DirectWitnessConstruction`, with the same
geometry `D`, generator bases `fG` and native compactifications:

* `FinalRetractionWitnessConstruction N` for every sound torus premise `N`
  (`directWitnessConstruction_of_finalRetractionWitnessConstruction`);
* the original `FinalOrdinaryPearlWitnessConstruction`
  (`directWitnessConstruction_of_finalOrdinaryPearlWitnessConstruction`);
* the Koszul-retraction variant `Torus.FinalOrdinaryPearlRetractionConstruction`
  (`directWitnessConstruction_of_finalOrdinaryPearlRetractionConstruction`);
* gate2's interior-representative variant of the retraction construction, stated inline
  (`directWitnessConstruction_of_interiorRetraction`).

The analytic premise of each implies `DirectCountPremises` (by the existing parity
consumers `countParity_of_regular_index` and `countParity_of_interiorAnalyticFields`) and
`DirectSpecPremises`, with no coverage hypothesis. The three witness obligations are the
outputs of the existing consumers: `SourceSelfNonzero` from the local premise, and units,
split generation and torus bijectivity from `comparison_of_countedAcceptance`, fed with the
completed closed--open injectivity that the torus premise supplies.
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

local instance directComparisonGroundModule
    (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K M :=
  Module.compHom M (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance directComparisonGroundTower
    (M : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The retraction witnesses with a sound torus premise give the direct witnesses: the local
retraction gives self-nonvanishing, and the counted comparison acceptance, with the
completed CO injectivity from `N.Sound`, gives units, generation and torus bijectivity. -/
theorem directWitnessesAt_of_finalRetractionWitnessesAt (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalRetractionWitnessesAt N i D fG fR fS fT) :
    DirectWitnessesAt i D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  refine ⟨fun hd hb htd htb hs ↦ ?_, fun hd hb htd htb hs F hobj hcounts ↦ ?_,
    fun hd hb htd htb hs F hobj hcounts ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, hlocal⟩ := h hd hb htd htb hs
    exact Pearl.sourceSelfNonzero_of_ordinaryLocalPSSRetraction _ χ _ _ _ hlocal
  · obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, -⟩ := h hd hb htd htb hs
    obtain ⟨U, UB, hunit, hgen, -⟩ :=
      comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ
        (V3.monotoneCategory S fS χ hd hb) .torus (MFCategory) F
        (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
        (hN i D fG fT htd htb pole PT fCOT hCOTpar hCOTbdy hnorm) (hcompare F hobj hcounts)
    exact ⟨U, UB, hunit, hgen⟩
  · obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, -⟩ := h hd hb htd htb hs
    obtain ⟨-, -, -, -, hTor⟩ :=
      comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ
        (V3.monotoneCategory S fS χ hd hb) .torus (MFCategory) F
        (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
        (hN i D fG fT htd htb pole PT fCOT hCOTpar hCOTbdy hnorm) (hcompare F hobj hcounts)
    exact hTor

/-- The original ordinary-pearl witnesses give the direct witnesses. -/
theorem directWitnessesAt_of_finalOrdinaryPearlWitnessesAt
    (h : FinalOrdinaryPearlWitnessesAt i D fG fR fS fT) :
    DirectWitnessesAt i D fG fR fS fT :=
  directWitnessesAt_of_finalRetractionWitnessesAt i D fG fR fS fT koszulTorusPremise
    koszulTorusPremise_sound
    (finalRetractionWitnessesAt_of_finalOrdinaryPearlWitnessesAt i D fG fR fS fT h)

/-- The witnesses with the Koszul-retraction torus premise give the direct witnesses. -/
theorem directWitnessesAt_of_finalOrdinaryPearlWitnessesAtRetraction
    (h : Torus.FinalOrdinaryPearlWitnessesAtRetraction i D fG fR fS fT) :
    DirectWitnessesAt i D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  refine ⟨fun hd hb htd htb hs ↦ ?_, fun hd hb htd htb hs F hobj hcounts ↦ ?_,
    fun hd hb htd htb hs F hobj hcounts ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, hlocal⟩ := h hd hb htd htb hs
    exact PaperFaithful.Pearl.sourceSelfNonzero_of_ordinaryLocalPSS _ χ _ _ _ hlocal
  · obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, -⟩ := h hd hb htd htb hs
    obtain ⟨U, UB, hunit, hgen, -⟩ :=
      comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ
        (V3.monotoneCategory S fS χ hd hb) .torus (MFCategory) F
        (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
        (Torus.completedGraphCOZero_injective_of_koszulRetraction G q βV βE D pole fT htd htb
          PT fCOT hCOTpar hCOTbdy hnorm) (hcompare F hobj hcounts)
    exact ⟨U, UB, hunit, hgen⟩
  · obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcompare, -⟩ := h hd hb htd htb hs
    obtain ⟨-, -, -, -, hTor⟩ :=
      comparison_of_countedAcceptance S (CO.quantumIncidence pole) ∅ χ
        (V3.monotoneCategory S fS χ hd hb) .torus (MFCategory) F
        (CO.completedGraphCOZero G q βV βE D pole fT htd htb PT fCOT hCOTpar hCOTbdy)
        (Torus.completedGraphCOZero_injective_of_koszulRetraction G q βV βE D pole fT htd htb
          PT fCOT hCOTpar hCOTbdy hnorm) (hcompare F hobj hcounts)
    exact hTor

end Graph

/-- **Nothing is lost (retraction route).** For every sound torus premise `N`. -/
theorem directWitnessConstruction_of_finalRetractionWitnessConstruction
    (N : TorusNormalizationPremise) (hN : N.Sound) (h : FinalRetractionWitnessConstruction N) :
    DirectWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  exact ⟨D, fG, hC, directCountPremises_of_analyticPremises i.graph D _ _ _ hA,
    directSpecPremises_of_analyticPremises i.graph D hA,
    directWitnessesAt_of_finalRetractionWitnessesAt i D fG _ _ _ N hN hL⟩

/-- **Nothing is lost (original route).** -/
theorem directWitnessConstruction_of_finalOrdinaryPearlWitnessConstruction
    (h : FinalOrdinaryPearlWitnessConstruction) : DirectWitnessConstruction :=
  directWitnessConstruction_of_finalRetractionWitnessConstruction koszulTorusPremise
    koszulTorusPremise_sound
    (finalRetractionWitnessConstruction_of_finalOrdinaryPearlWitnessConstruction h)

/-- **Nothing is lost (Koszul-retraction torus premise).** -/
theorem directWitnessConstruction_of_finalOrdinaryPearlRetractionConstruction
    (h : Torus.FinalOrdinaryPearlRetractionConstruction) : DirectWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  exact ⟨D, fG, hC, directCountPremises_of_analyticPremises i.graph D _ _ _ hA,
    directSpecPremises_of_analyticPremises i.graph D hA,
    directWitnessesAt_of_finalOrdinaryPearlWitnessesAtRetraction i D fG _ _ _ hL⟩

/-- **Nothing is lost (interior-representative analytic premise).** The hypothesis is the
body of gate2's `FinalInteriorRetractionWitnessConstruction N`, stated inline. -/
theorem directWitnessConstruction_of_interiorRetraction (N : TorusNormalizationPremise)
    (hN : N.Sound)
    (h : ∀ i : ClassesInput,
      ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
          (V2.decoratedLabels i.graph))
        (fG : ∀ X Y, Fintype (D.Generators X Y))
        (hC : GraphNativeCompactifications i.graph i.cubic D),
        InteriorAnalyticPremises i.graph D ∧
        FinalRetractionWitnessesAt N i D fG
          (positiveRigidFiniteness_of_nativeCompactification D _ _ hC.1)
          (positiveRigidFiniteness_of_nativeCompactification _ _ _ hC.2.1)
          (positiveRigidFiniteness_of_nativeCompactification _ _ _ hC.2.2)) :
    DirectWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  exact ⟨D, fG, hC, directCountPremises_of_interiorAnalyticPremises i.graph D _ _ _ hA,
    directSpecPremises_of_interiorAnalyticPremises i.graph D hA,
    directWitnessesAt_of_finalRetractionWitnessesAt i D fG _ _ _ N hN hL⟩

end JainFirst.Unconditional
