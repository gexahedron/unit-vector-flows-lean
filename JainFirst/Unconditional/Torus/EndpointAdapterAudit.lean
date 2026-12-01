module

public import JainFirst.Unconditional.Torus.EndpointAdapter

/-- info: 'JainFirst.Unconditional.Torus.graphCountPremises_of_finalOrdinaryPearlWitnessesAtRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Torus.graphCountPremises_of_finalOrdinaryPearlWitnessesAtRetraction

/-- info: 'JainFirst.Unconditional.Torus.finalOrdinaryPearlWitnessesAtRetraction_of_finalOrdinaryPearlWitnessesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Torus.finalOrdinaryPearlWitnessesAtRetraction_of_finalOrdinaryPearlWitnessesAt

/-- info: 'JainFirst.Unconditional.Torus.finalOrdinaryPearlRetractionConstruction_of_finalOrdinaryPearlWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Torus.finalOrdinaryPearlRetractionConstruction_of_finalOrdinaryPearlWitnesses

/-- info: 'JainFirst.Unconditional.Torus.jainFirstConjecture_of_finalOrdinaryPearlRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Torus.jainFirstConjecture_of_finalOrdinaryPearlRetraction

/-- The exact type of the adapter (checked by elaboration, independent of how `#check` prints
binder names and universe parameters). -/
example : JainFirst.Unconditional.Torus.FinalOrdinaryPearlRetractionConstruction →
    JainFirst.JainFirstConjecture :=
  JainFirst.Unconditional.Torus.jainFirstConjecture_of_finalOrdinaryPearlRetraction
