module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.SideFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.NeckFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ConstantSign
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ChartPath
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ChordEnd
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.EndSide
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.SideCharts
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.LoopCover

/-!
# Axiom audit for CD-5 (agents `cd-loop`, `cd-loop2`, node `cap-degree`)

Every theorem of the modules `Degree/Loop/{OrientedCover, SideFrames, NeckFrames, ConstantSign, ChartPath, DeepFrames,
ChordEnd, EndSide, SideCharts, LoopCover}` depends exactly on `propext`, `Classical.choice`, `Quot.sound`; in particular
the final theorem `excisionLoop_maslov_even`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopOfReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopOfReal_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopMat_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sum_single_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sum_single_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.toLin'_loopMat_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.toLin'_loopMat_ofReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopMat_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopMat_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_loopMat_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_loopMat_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_loopMat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_loopMat_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_loopCx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_loopCx

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_loopCx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_loopCx

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_loopUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_loopUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopUnit_mul_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopUnit_mul_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopUnit_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopUnit_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousAt_loopUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousAt_loopUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_loopMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_loopMat

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.det_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.phase_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.phase_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.norm_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.norm_phase

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.continuous_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.continuous_phase

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.coe_phaseMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.coe_phaseMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.maslovPhase_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopOrientedCover.maslovPhase_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_even_of_orientedCover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_even_of_orientedCover

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_loopAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_loopAmb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopAmb_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.brane_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.brane_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mfderiv_brane_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mfderiv_brane_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_loopAmb_eq_brane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_loopAmb_eq_brane

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.range_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.range_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.exists_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.LoopBraneFrame.exists_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_continuous_loopBraneFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_continuous_loopBraneFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_eq_comp_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_eq_comp_of_orientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_chartCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_chartCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.one_le_exp_pi_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.one_le_exp_pi_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapFrame_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapFrame_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFrame_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFrame_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.range_loopSideFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.range_loopSideFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_id_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_id_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapFrame_neck_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapFrame_neck_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFrame_neck_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFrame_neck_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_pos_of_continuous_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_pos_of_continuous_frames

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.equivFun_symm_eq_comp_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.equivFun_symm_eq_comp_of_orientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chartFrame_pos_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chartFrame_pos_of_path

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mfderiv_congr_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mfderiv_congr_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.tube_mfderiv_loopBraneFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.tube_mfderiv_loopBraneFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endC_loopBraneFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endC_loopBraneFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sideLabels_selectedEndModel_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sideLabels_selectedEndModel_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_lower_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_lower_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_upper_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_upper_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_chartSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_chartSegment

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_lower_point_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_lower_point_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_upper_point_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chordEnd_upper_point_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endSide_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endSide_tendsto

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endFilter_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endFilter_neBot

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.eventually_le_signedStripTailLength' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.eventually_le_signedStripTailLength

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_deep_flow_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_deep_flow_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endC_deep_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endC_deep_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loop_mem_endHalfStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loop_mem_endHalfStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopSideFrame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopSideFrame_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endC_side_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endC_side_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loop_exists_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loop_exists_arc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_loopSideChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_loopSideChart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopPos_of_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopPos_of_common

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.range_loopStartFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.range_loopStartFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopStartFrame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopStartFrame_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isOpen_loopCapSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isOpen_loopCapSet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopCapSet_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopCapSet_unique

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_loopCapFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_loopCapFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.injective_loopCapFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.injective_loopCapFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.range_loopCapFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.range_loopCapFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopCapNeck_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopCapNeck_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.loopNeck_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.loopNeck_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.excisionLoop_maslov_even_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.excisionLoop_maslov_even_of_nonempty

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.excisionLoop_maslov_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.excisionLoop_maslov_even
