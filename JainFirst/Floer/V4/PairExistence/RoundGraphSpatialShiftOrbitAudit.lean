module

import JainFirst.Native.StripAnalysis.WeightedJetDerivative
import JainFirst.Native.StripAnalysis.StripJetParameter
import JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds
import JainFirst.Native.StripAnalysis.StripRecoveryVelocityBounds
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryVelocity
import JainFirst.Native.StripChartShiftFamily
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialShiftDerivative
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialShiftOrbit

/-! Kernel checks for the actual nearby weighted longitudinal orbit. -/

/-- info: 'JainFirst.Native.StripAnalysis.exists_hasDerivAt_of_uniform_exp_stripJet_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_hasDerivAt_of_uniform_exp_stripJet_derivative

/-- info: 'JainFirst.Native.StripAnalysis.stripJet_zero_eq_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJet_zero_eq_open

/-- info: 'JainFirst.Native.StripAnalysis.stripJet_eq_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJet_eq_smul_zero

/-- info: 'JainFirst.Native.StripAnalysis.hasDerivAt_stripJet_zero_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.hasDerivAt_stripJet_zero_parameter

/-- info: 'JainFirst.Native.StripAnalysis.continuousOn_stripJet_zero_of_contDiffOn_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.continuousOn_stripJet_zero_of_contDiffOn_open

/-- info: 'JainFirst.Native.StripAnalysis.exists_strip_longitudinal_bounds_of_chordJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_strip_longitudinal_bounds_of_chordJets

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripRecovery_velocityJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripRecovery_velocityJet_bound

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialRecovery_velocity_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialRecovery_velocity_eq_frame

/-- info: 'JainFirst.NativeInterface.V2.exists_eventually_shifted_state_of_openEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_eventually_shifted_state_of_openEmbedding

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialShiftDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialShiftDerivative

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialShiftOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialShiftOrbit
