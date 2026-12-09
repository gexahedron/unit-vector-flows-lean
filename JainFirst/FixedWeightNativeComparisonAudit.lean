module

public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
public import JainFirst.Floer.V4.PairExistence.RoundGraphCompactNeck
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompactification
public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Native.StripAnalysis.StripThreePieceCutoffs

/-! Exact axiom audit of the physical coordinate model and the fixed-weight operator comparisons. -/

/-- info: 'JainFirst.Native.StripAnalysis.stripJetOperator_smoothWeightSplice_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_smoothWeightSplice_gauge

/-- info: 'JainFirst.Native.StripAnalysis.stationary_smoothWeightSplice_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stationary_smoothWeightSplice_isInvertible

/-- info: 'JainFirst.Native.StripAnalysis.exists_weightedRightInverse_of_smoothWeightSpliceSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_weightedRightInverse_of_smoothWeightSpliceSymbol

/-- info: 'JainFirst.Native.StripAnalysis.abs_stripWeightLogDerivative_sub_directional_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.abs_stripWeightLogDerivative_sub_directional_le

/-- info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_directional_of_variablePrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_directional_of_variablePrincipal

/-- info: 'JainFirst.Floer.V4.roundGraphCompactNeck_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphCompactNeck_eq

/-- info: 'JainFirst.Floer.V4.exists_roundGraphCompactNeck_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphCompactNeck_ball

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_ae

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_zero_isWeakCauchyRiemannOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_zero_isWeakCauchyRiemannOn

/-- info: 'JainFirst.Native.StripAnalysis.StripFibreMap.norm_sourceMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.StripFibreMap.norm_sourceMap_le

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoff_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoff_uniform

/-- info: 'JainFirst.Floer.V4.chordFlowSplicedCompactTube_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowSplicedCompactTube_pullback

/-- info: 'JainFirst.Floer.V4.continuousOn_chordFlowSplicedCompactTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuousOn_chordFlowSplicedCompactTube

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.norm_spatialRemainder_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.norm_spatialRemainder_sub_le

/-- info: 'JainFirst.StripGluing.abs_deriv_threeStripSourceWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripGluing.abs_deriv_threeStripSourceWeight_le
