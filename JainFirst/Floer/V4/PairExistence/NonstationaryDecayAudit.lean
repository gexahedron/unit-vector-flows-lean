module

import JainFirst.Floer.V4.PairExistence.ChordTailReflection
import JainFirst.Floer.V4.PairExistence.RoundGraphNegativeTailEnergy
import JainFirst.Floer.V4.PairExistence.ChordEndSmoothCoordinates
import JainFirst.Floer.V4.PairExistence.ChordWindowEnergy
import JainFirst.Floer.V4.PairExistence.ChordWindowGradient
import JainFirst.Floer.V4.PairExistence.ChordDecayTransport
import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import JainFirst.Floer.V4.PairExistence.ChordHalfPlaneJets
import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import JainFirst.Floer.V4.PairExistence.ChordStripWindowJets
import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import JainFirst.Floer.V4.PairExistence.ChordEndChartRates
import JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-- info: 'JainFirst.Floer.V4.stripEnd_negativeAreaTail_le_exp_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripEnd_negativeAreaTail_le_exp_of_coercive

/-- info: 'JainFirst.Floer.V4.exists_roundGraphPairData_negativeTailEnergyDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphPairData_negativeTailEnergyDecay

/-- info: 'JainFirst.Floer.V4.exists_roundGraphPairData_uniform_negativeTailEnergyDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphPairData_uniform_negativeTailEnergyDecay

/-- info: 'JainFirst.Floer.V4.contDiffOn_chordEndChartStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_chordEndChartStructure

/-- info: 'JainFirst.Floer.V4.chordEndChartStructure_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordEndChartStructure_apply_apply

/-- info: 'JainFirst.Floer.V4.stripWindow_norm_pow_four_le_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripWindow_norm_pow_four_le_integral_sq

/-- info: 'JainFirst.Floer.V4.stripWindow_eventually_norm_le_exp_of_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripWindow_eventually_norm_le_exp_of_integral_sq

/-- info: 'JainFirst.Floer.V4.exists_stripEnd_C1_of_area_exp_and_uniform_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_stripEnd_C1_of_area_exp_and_uniform_second

/-- info: 'JainFirst.Floer.V4.exists_scaled_coordinate_iteratedFDerivWithin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_scaled_coordinate_iteratedFDerivWithin_le

/-- info: 'JainFirst.Floer.V4.exponentialChordAsymptotics_of_chordFlow_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exponentialChordAsymptotics_of_chordFlow_coordinates

/-- info: 'JainFirst.Floer.V4.exists_uniform_halfPlane_jets_of_area_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_uniform_halfPlane_jets_of_area_tendsto_zero

/-- info: 'JainFirst.Floer.V4.roundGraphHeightPairData_vectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightPairData_vectorField

/-- info: 'JainFirst.Floer.V4.roundGraphHeightPairData_complexStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightPairData_complexStructure

/-- info: 'JainFirst.Floer.V4.roundGraphHeightPairData_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightPairData_zero_iff

/-- info: 'JainFirst.Floer.V4.roundGraphHeightPairData_nativeNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightPairData_nativeNondegenerate

/-- info: 'JainFirst.Floer.V4.roundGraphHeightPairGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightPairGenerators

/-- info: 'JainFirst.Floer.V4.chordFlowStraightened_cr_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightened_cr_closed

/-- info: 'JainFirst.Floer.V4.chordFlowStraightened_isPseudoholomorphicOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightened_isPseudoholomorphicOn

/-- info: 'JainFirst.Floer.V4.chordFlowStraightened_area_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightened_area_integrable

/-- info: 'JainFirst.Floer.V4.chordFlowStraightened_tendsto_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightened_tendsto_end

/-- info: 'JainFirst.Floer.V4.exists_scaled_stripWindow_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_scaled_stripWindow_jets

/-- info: 'JainFirst.Floer.V4.exists_chordFlow_commonInputC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_chordFlow_commonInputC1

/-- info: 'JainFirst.Floer.V4.exists_chordFlow_commonOutputC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_chordFlow_commonOutputC1

/-- info: 'JainFirst.Floer.V4.exists_centered_stripEnd_chart_jet_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_centered_stripEnd_chart_jet_le_exp

/-- info: 'JainFirst.Floer.V4.chordFlow_eq_productRotation_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlow_eq_productRotation_of_height

/-- info: 'JainFirst.Floer.V4.chordFlowPulledStructure_eq_round_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowPulledStructure_eq_round_of_height
