module

public import JainFirst.PaperFaithful.FinalGraph
public import JainFirst.PaperFaithful.RootNative
public import JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations

/-!
# Joint witnesses for the existing counted-acceptance route

The lower assertions refer to the same graph datum as the construction proof.
The ordinary geometry and its generators are passed through the counted package.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration

section Lower

variable (i : ClassesInput)
  (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
    (V2.decoratedLabels i.graph))
  (fG : ∀ X Y, Fintype (D.Generators X Y))
  (fR : PositiveRigidFiniteness D)
  (fS : PositiveRigidFiniteness (V2.pullbackGeometry D
    (some : V2.Label → Option V2.Label)))
  (fT : PositiveRigidFiniteness (CO.universalGeometry i.graph D))

local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
local notation "T" => CO.universalGeometry i.graph D
local notation "w" => CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift

/-- The lower graph construction and both acceptances on its exact witness. -/
@[expose] def FinalGraphWitnessesAt : Prop :=
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI : ∀ X Y : Unit, Fintype ((T).Generators X Y) := fun _ _ ↦ fG none none
  ∀ (hd : CountParity S fS) (hb : WeightedBoundary S fS w)
    (htd : CountParity T fT)
    (htb : RingWeightedBoundary T fT
      (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
    (hs : ∀ X : V2.Label,
      MixedScalarSquare D fR (completedWeight i.graph i.weight i.vertexLift i.edgeLift)
        none (some X) (completedPotential i.weight)),
    let C := monotoneCategory S fS w hd hb
    ∃ d : FinalGraphData (fG := fG) i.graph i.cubic i.weight i.vertexWeights
        i.vertexLift i.edgeLift D fR fT C htd htb hs w,
      ∃ hc : FinalGraphConstructed (fG := fG) i.graph i.cubic i.weight i.vertexWeights
          i.vertexLift i.edgeLift D fR fT w C htd htb hs d,
        FinalGraphCited (fG := fG) i.graph i.cubic i.weight i.vertexWeights
          i.vertexLift i.edgeLift D fR fT w C htd htb hs d hc ∧
        FinalGraphAdaptation (fG := fG) i.graph i.cubic i.weight i.vertexWeights
          i.vertexLift i.edgeLift D fR fT w C htd htb hs d hc

private theorem fixedCountedAcceptances_of_witnessesAt
    (h : FinalGraphWitnessesAt i D fG fR fS fT) :
    FixedCountedAcceptances i.graph i.cubic i.weight i.vertexWeights
      i.vertexLift i.edgeLift D fG fR fS fT := by
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  intro hd hb htd htb hs
  obtain ⟨d, hc, hlit, ha⟩ := h hd hb htd htb hs
  exact fixedCountedAcceptances_of_finalGraph (fG := fG) i.graph i.cubic i.weight
    i.vertexWeights i.vertexLift i.edgeLift D fR fT w
    (monotoneCategory S fS w hd hb) htd htb hs d hc hlit ha

end Lower

/-- Joint ordinary and lower witnesses on the same geometry and generator bases. -/
@[expose] def FinalGraphWitnessConstruction : Prop :=
  ∀ i : ClassesInput,
      ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
          (V2.decoratedLabels i.graph))
        (fG : ∀ X Y, Fintype (D.Generators X Y))
        (hN : GraphNativeCompactifications i.graph i.cubic D),
        AnalyticPremises i.graph D ∧
          FinalGraphWitnessesAt i D fG
            (positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1)
            (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1)
            (positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2)

/-- Assemble the actual ordinary and lower witnesses into the existing counted package. -/
theorem countedAcceptanceConstruction_of_finalGraphWitnesses
    (h : FinalGraphWitnessConstruction) :
    CountedAcceptanceConstruction := by
  intro i
  obtain ⟨D, fG, hN, hA, hL⟩ := h i
  exact ⟨D, fG,
    positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1,
    positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1,
    positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2,
    hA, nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hN,
    fixedCountedAcceptances_of_witnessesAt _ _ _ _ _ _ hL⟩

/-- The unchanged Jain target follows from the explicitly shared construction witnesses. -/
theorem jainFirstConjecture_of_finalGraphWitnesses
    (h : FinalGraphWitnessConstruction) : JainFirstConjecture :=
  jainFirstConjecture_of_countedAcceptances
    (countedAcceptanceConstruction_of_finalGraphWitnesses h)

end JainFirst.PaperFaithful
