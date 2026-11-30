module

import JainFirst.Floer.CalibratedBlockStructures
import JainFirst.Floer.CalibratedBlockStructureSmooth
import JainFirst.Floer.V4.BlockStructureComponentLimits

/-! Axiom checks for the literal stable component limits of the selected block structure. -/

/--
info: 'JainFirst.NativeInterface.V2.calibratedBlockStructureParameters_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.calibratedBlockStructureParameters_tendsto

/--
info: 'JainFirst.NativeInterface.V2.projectiveBlockStructure_limit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockStructure_limit_eq

/--
info: 'JainFirst.NativeInterface.V2.projectiveBlockStructure_eq_of_affine_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockStructure_eq_of_affine_frame

/--
info: 'JainFirst.NativeInterface.V2.projectiveBlockStructure_calibrated_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockStructure_calibrated_eq

/--
info: 'JainFirst.NativeInterface.V2.exists_projectiveBlockStructure_smoothNearCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_projectiveBlockStructure_smoothNearCompact

/--
info: 'JainFirst.Floer.V4.componentStructure_tendsto_of_block_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentStructure_tendsto_of_block_selection
