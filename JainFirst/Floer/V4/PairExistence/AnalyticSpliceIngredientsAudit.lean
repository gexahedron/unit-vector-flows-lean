module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import JainFirst.Native.StripAnalysis.StripUnweightedSurjectivity
public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator
public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
public import JainFirst.Floer.V4.PairExistence.RoundGraphChordReadout
public import JainFirst.Floer.V4.PairExistence.CompactAlignedFibreRadius

/-! Exact axiom checks for the verified native splice ingredients. -/

/-- info: 'JainFirst.Native.StripAnalysis.stripJetOperator_weightGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_weightGauge

/-- info: 'JainFirst.Native.StripAnalysis.norm_translateStripSource_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_translateStripSource_apply

/-- info: 'JainFirst.Native.StripAnalysis.stripJetOperator_surjective_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_surjective_unweighted

/-- info: 'JainFirst.Native.StripAnalysis.norm_nativeFibre_spliceCommutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_nativeFibre_spliceCommutator_le

/-- info: 'JainFirst.Native.StripAnalysis.exists_nativeFibreSplice_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_nativeFibreSplice_rightInverse

/-- info: 'JainFirst.Floer.V4.hasFDerivAt_chordSplicedCoordinate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasFDerivAt_chordSplicedCoordinate_zero

/-- info: 'JainFirst.Floer.V4.chordSplicedCoordinate_mem_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordSplicedCoordinate_mem_plane

/-- info: 'JainFirst.Floer.V4.roundGraphChordReadout_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphChordReadout_eq_actual

/-- info: 'JainFirst.Floer.V4.exists_compact_alignedFibre_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_compact_alignedFibre_radius
