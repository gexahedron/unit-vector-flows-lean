module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndex

/-! Public axiom checks for the actual graph index reduction and gauge maps. -/

/-- info: 'JainFirst.Native.StripAnalysis.StripFibreMap.targetMap_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.StripFibreMap.targetMap_leftInverse

/-- info: 'JainFirst.Native.StripAnalysis.StripFibreMap.sourceMap_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.StripFibreMap.sourceMap_leftInverse

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_fibreGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_fibreGauge

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts

/-- info: 'JainFirst.Native.StripAnalysis.stripJetOperator_intertwines_fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_intertwines_fibreMap

/-- info: 'JainFirst.Native.StripAnalysis.surjective_stripJetOperator_iff_of_fibreGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.surjective_stripJetOperator_iff_of_fibreGauge
