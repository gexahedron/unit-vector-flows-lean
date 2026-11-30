module

public import JainFirst.Unconditional.Marked.MinimalFields
public import JainFirst.Unconditional.Final.RetractionWitness
import all JainFirst.Unconditional.Final.RetractionWitness

/-!
# The Gate 8 clause of the working endpoint, reduced to its minimal statements

`JainFirst.Unconditional.FinalRetractionWitnessesAt` asks, for every own-count functor `F`
of the literal source category `C = monotoneCategory S fS χ …` on `S = V2.pullbackGeometry D
some`, for `CountedComparisonAcceptance S (CO.quantumIncidence pole) ∅ χ C .torus MF F
completed` with `completed = CO.completedGraphCOZero …` on the selected universal-torus data.

`FinalMinimalWitnessesAt` is the same proposition with that acceptance replaced by
`Marked.MinimalComparisonFields` on the same literal objects. The two are equivalent under
the sound torus premise (`finalMinimalWitnessesAt_iff`), and the minimal version alone
suffices for the unchanged Jain target (`jainFirstConjecture_of_finalMinimalWitnesses_of_sound`).

These are conditional adapters. The geometric content of the minimal fields is open.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped BigOperators

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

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

/-- `FinalRetractionWitnessesAt` with the counted comparison acceptance replaced by the
minimal statements on the same literal objects: geometry `S`, incidence
`CO.quantumIncidence pole`, unit cell `∅`, character `χ`, category `C`, generator `.torus`,
matrix factorizations and the same own-count functor. -/
@[expose] def FinalMinimalWitnessesAt : Prop :=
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
        MinimalComparisonFields S (CO.quantumIncidence pole) (∅ : Finset (Dart i.Edge)) χ C
          .torus (MFCategory) F) ∧
      Pearl.OrdinaryLocalPSSRetraction C χ
        (vertexWeights G i.cubic q) (vertexWeights_inverse_sum G i.cubic q i.vertexWeights)
        (fun e : Fin (Fintype.card i.Edge) ↦ q ((Fintype.equivFin i.Edge).symm e, false))

/-- Sufficiency: the minimal Gate 8 statements give the existing witnesses, with every
other field (torus premise, local retraction) unchanged. -/
theorem finalRetractionWitnessesAt_of_minimal
    (h : FinalMinimalWitnessesAt N i D fG fR fS fT) :
    FinalRetractionWitnessesAt N i D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  intro hd hb htd htb hs
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hmin, hlocal⟩ := h hd hb htd htb hs
  exact ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm,
    fun F hobj hown ↦ countedComparisonAcceptance_of_minimal _ _ _ _ _ _ _ F _
      (hmin F hobj hown), hlocal⟩

/-- Necessity under the sound torus premise: nothing is lost by the reduction. -/
theorem finalMinimalWitnessesAt_of_retraction (hN : N.Sound)
    (h : FinalRetractionWitnessesAt N i D fG fR fS fT) :
    FinalMinimalWitnessesAt N i D fG fR fS fT := by
  let := fG
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  intro hd hb htd htb hs
  obtain ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm, hcmp, hlocal⟩ := h hd hb htd htb hs
  have hco := hN i D fG fT htd htb pole PT fCOT hCOTpar hCOTbdy hnorm
  exact ⟨pole, PT, fCOT, hCOTpar, hCOTbdy, hnorm,
    fun F hobj hown ↦ minimal_of_countedComparisonAcceptance _ _ _ _ _ _ _ F _ hco
      (hcmp F hobj hown), hlocal⟩

/-- Under the sound torus premise the two forms of the witnesses are equivalent. -/
theorem finalMinimalWitnessesAt_iff (hN : N.Sound) :
    FinalMinimalWitnessesAt N i D fG fR fS fT ↔ FinalRetractionWitnessesAt N i D fG fR fS fT :=
  ⟨finalRetractionWitnessesAt_of_minimal N i D fG fR fS fT,
    finalMinimalWitnessesAt_of_retraction N i D fG fR fS fT hN⟩

end Graph

/-- `FinalRetractionWitnessConstruction` with the Gate 8 clause in minimal form. -/
@[expose] def FinalMinimalWitnessConstruction (N : TorusNormalizationPremise) : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : GraphNativeCompactifications i.graph i.cubic D),
      AnalyticPremises i.graph D ∧
      FinalMinimalWitnessesAt N i D fG
        (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
        (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

/-- The minimal construction gives the existing reduced-local construction. -/
theorem finalRetractionWitnessConstruction_of_minimal (N : TorusNormalizationPremise)
    (h : FinalMinimalWitnessConstruction N) : FinalRetractionWitnessConstruction N := by
  intro i
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  exact ⟨D, fG, hC, hA, finalRetractionWitnessesAt_of_minimal N i D fG _ _ _ hL⟩

/-- Under a sound torus premise, nothing is lost at the construction level. -/
theorem finalMinimalWitnessConstruction_of_retraction (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalRetractionWitnessConstruction N) :
    FinalMinimalWitnessConstruction N := by
  intro i
  obtain ⟨D, fG, hC, hA, hL⟩ := h i
  exact ⟨D, fG, hC, hA, finalMinimalWitnessesAt_of_retraction N i D fG _ _ _ hN hL⟩

/-- The unchanged Jain target from the minimal Gate 8 form of the witnesses and a sound
torus premise. Conditional: every premise of `FinalMinimalWitnessConstruction N` is open. -/
theorem jainFirstConjecture_of_finalMinimalWitnesses_of_sound (N : TorusNormalizationPremise)
    (hN : N.Sound) (h : FinalMinimalWitnessConstruction N) : JainFirstConjecture :=
  jainFirstConjecture_of_finalRetractionWitnesses_of_sound N hN
    (finalRetractionWitnessConstruction_of_minimal N h)

end JainFirst.Unconditional.Marked
