module

public import JainFirst.Unconditional.Final.Native.Adapter
public import JainFirst.Unconditional.Final.Native.Controls

/-!
# Axiom audit for the corrected final interface and its adapter

`jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses` is a conditional theorem: its premise
`FinalNativeOrdinaryPearlWitnessConstruction` is the open acceptance target of the campaign.
-/

/-- info: 'JainFirst.Unconditional.Final.Native.admissibleWeight_polygonEndGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.admissibleWeight_polygonEndGap

/-- info: 'JainFirst.Unconditional.Final.Native.polygonRegularityAcceptance_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.polygonRegularityAcceptance_of_charts

/-- info: 'JainFirst.Unconditional.Final.Native.polygonRegularityAcceptance_of_nativeAnalysisAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.polygonRegularityAcceptance_of_nativeAnalysisAt

/-- info: 'JainFirst.Unconditional.Final.Native.unaryOrbitLaw_of_nativeAnalysisAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.unaryOrbitLaw_of_nativeAnalysisAt

/-- info: 'JainFirst.Unconditional.Final.Native.stableOrbitLaw_of_nativeAnalysisAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.stableOrbitLaw_of_nativeAnalysisAt

/-- info: 'JainFirst.Unconditional.Final.Native.countParity_of_nativeAnalysisAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.countParity_of_nativeAnalysisAt

/-- info: 'JainFirst.Unconditional.Final.Native.directCountPremises_of_finalNativeGate2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.directCountPremises_of_finalNativeGate2

/-- info: 'JainFirst.Unconditional.Final.Native.directSpecPremises_of_finalNativeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.directSpecPremises_of_finalNativeSpec

/-- info: 'JainFirst.Unconditional.Final.Native.comparisonOutputs_of_finalNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.comparisonOutputs_of_finalNative

/-- info: 'JainFirst.Unconditional.Final.Native.directWitnessesAt_of_finalNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.directWitnessesAt_of_finalNative

/-- info: 'JainFirst.Unconditional.Final.Native.directWitnessConstruction_of_finalNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.directWitnessConstruction_of_finalNative

/-- info: 'JainFirst.Unconditional.Final.Native.jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses

/-- info: 'JainFirst.Unconditional.Final.Native.finalNativeSpec_selectedGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.Native.finalNativeSpec_selectedGeometry

/-- The adapter has exactly the advertised type. -/
example : JainFirst.Unconditional.Final.Native.FinalNativeOrdinaryPearlWitnessConstruction →
    JainFirst.JainFirstConjecture :=
  JainFirst.Unconditional.Final.Native.jainFirstConjecture_of_finalNativeOrdinaryPearlWitnesses
