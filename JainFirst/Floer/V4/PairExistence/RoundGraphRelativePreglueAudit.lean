module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePregluing
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueDerivative

/-! Verify that the physical pregluing, model derivative, and native
weighted L4 result use only the standard Lean axioms. -/

/--
info: 'JainFirst.Floer.V4.chordFlowChartPreglue_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowChartPreglue_left

/--
info: 'JainFirst.Floer.V4.chordFlowChartPreglue_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowChartPreglue_right

/--
info: 'JainFirst.Floer.V4.eventually_chordFlowChartPreglue_compactified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.eventually_chordFlowChartPreglue_compactified

/--
info: 'JainFirst.Floer.V4.chordFlowChartPreglue_residual_zero_off_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowChartPreglue_residual_zero_off_neck

/--
info: 'JainFirst.Floer.V4.exists_normalized_roundGraphRelativeChordChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_normalized_roundGraphRelativeChordChart

/--
info: 'JainFirst.Floer.V4.exists_roundGraphRelativePreglue_round_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePreglue_round_ball

/--
info: 'JainFirst.Floer.V4.exists_roundGraphRelativePreglue_commonTailC1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePreglue_commonTailC1

/--
info: 'JainFirst.Floer.V4.eventually_chordFlowPreglue_coordinate_buffer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.eventually_chordFlowPreglue_coordinate_buffer

/--
info: 'JainFirst.Floer.V4.chordFlowPreglue_coordinate_smoothOn_buffer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowPreglue_coordinate_smoothOn_buffer

/--
info: 'JainFirst.Floer.V4.eventually_chordFlowPreglue_coordinate_neck_C1_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.eventually_chordFlowPreglue_coordinate_neck_C1_le_exp

/--
info: 'JainFirst.Floer.V4.chordFlowPreglue_neckResidual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowPreglue_neckResidual

/--
info: 'JainFirst.Floer.V4.hasFDerivAt_chartPreglueJetMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasFDerivAt_chartPreglueJetMap

/--
info: 'JainFirst.Floer.V4.exists_weightedChartPreglueResidual_L4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_weightedChartPreglueResidual_L4

/--
info: 'JainFirst.Floer.V4.exists_chartPreglueDerivativeDefectL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_chartPreglueDerivativeDefectL4

/--
info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_twoStripPregluing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_twoStripPregluing
