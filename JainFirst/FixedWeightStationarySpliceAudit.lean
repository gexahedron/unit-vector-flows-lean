module

public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
public import JainFirst.Floer.V4.PairExistence.RoundGraphChordReadoutTail

/-! Exact axiom audit of the stationary directional model and the physical
splice's coefficient and compactified chart readouts. -/

/-- info: 'JainFirst.Native.StripAnalysis.stationaryDirectionalStrip_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stationaryDirectionalStrip_isInvertible

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialCentreJetCoefficient_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialCentreJetCoefficient_ae

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialLinearization_eq_centreJetOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialLinearization_eq_centreJetOperator

/-- info: 'JainFirst.Floer.V4.chordFlowSplicedTube_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowSplicedTube_eq_chart

/-- info: 'JainFirst.Floer.V4.chordFlowSplicedTube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowSplicedTube_zero

/-- info: 'JainFirst.Floer.V4.chordSplicedCoordinate_mem_common_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordSplicedCoordinate_mem_common_trace

/-- info: 'JainFirst.Floer.V4.exists_two_compactTails_mem_after_fixedTrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_two_compactTails_mem_after_fixedTrim

/-- info: 'JainFirst.Floer.V4.exists_roundGraphChordReadout_end_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphChordReadout_end_alignment

