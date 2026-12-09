module

import JainFirst.Native.StripAnalysis.JetOperator
import JainFirst.Native.StripAnalysis.CRCoefficient
import JainFirst.Native.StripAnalysis.Sobolev
import JainFirst.Native.StripAnalysis.Rellich
import JainFirst.Native.StripAnalysis.FibreDefect
import JainFirst.Native.StripAnalysis.FibrePartition
import JainFirst.Native.StripAnalysis.DefectBounds
import JainFirst.Native.StripAnalysis.CoordinateChangeEstimates

/-!
# Axiom audit for the arbitrary-fibre native strip analysis
-/

/--
info: 'JainFirst.Native.StripAnalysis.stripJetOperator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_ae

/--
info: 'JainFirst.Native.StripAnalysis.norm_stripJetOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.norm_stripJetOperator_le

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripCRJetCoefficient_lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripCRJetCoefficient_lp

/--
info: 'JainFirst.Native.StripAnalysis.stripW1p_hasWeakFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripW1p_hasWeakFDeriv

/--
info: 'JainFirst.Native.StripAnalysis.stripSobolevValue_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripSobolevValue_injective

/--
info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_window

/--
info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_mul_of_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_mul_of_exp_decay

/--
info: 'JainFirst.Native.StripAnalysis.stripJetOperator_fibreField_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_fibreField_defect

/--
info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay

/--
info: 'JainFirst.Native.StripAnalysis.stripFibrePartition_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripFibrePartition_source

/--
info: 'JainFirst.Native.StripAnalysis.stripFibrePartition_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripFibrePartition_target

/--
info: 'JainFirst.Native.StripAnalysis.memLp_and_expDecay_stripFibreCRCorrection_of_endBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.memLp_and_expDecay_stripFibreCRCorrection_of_endBounds

/--
info: 'JainFirst.Native.StripAnalysis.stripFibreCRCorrection_pullbackZerothOrder_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.stripFibreCRCorrection_pullbackZerothOrder_eq_zero

/--
info: 'JainFirst.Native.StripAnalysis.norm_stripPullbackZerothOrder_le_expDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.norm_stripPullbackZerothOrder_le_expDecay

/--
info: 'JainFirst.Native.StripAnalysis.norm_fderiv_stripFibre_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.norm_fderiv_stripFibre_comp_le
