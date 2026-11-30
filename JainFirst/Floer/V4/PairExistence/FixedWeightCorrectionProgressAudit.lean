module

import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeDirectionalRegularity
import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeStationaryNeck
import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTrace
import JainFirst.Floer.V4.PairExistence.SpatialStripNewtonCorrection
import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol
import JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice
import JainFirst.Native.StripAnalysis.StripFibreCutOperator

/-! Axiom guards for the actual geometric-domain trace and literal
weighted correction pieces. -/

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_directional_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_directional_rightInverse

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_stationaryNeck_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_stationaryNeck_isInvertible

/-- info: 'JainFirst.Floer.V4.chordFlowSplicedTube_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowSplicedTube_mem_boundary

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.exists_spatialOffsetSection_zero_in_nativeSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.exists_spatialOffsetSection_zero_in_nativeSlice

/-- info: 'JainFirst.Native.StripAnalysis.cutoff_spliceSymbol_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.cutoff_spliceSymbol_commutator

/-- info: 'JainFirst.Native.StripAnalysis.norm_stationarySpliceSymbol_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_stationarySpliceSymbol_commutator_le

/-- info: 'JainFirst.Native.StripAnalysis.exists_uniform_fixedWeight_nativeSplice_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_uniform_fixedWeight_nativeSplice_rightInverse

/-- info: 'JainFirst.Native.StripAnalysis.norm_nativeFibre_cutCommutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_nativeFibre_cutCommutator_le
