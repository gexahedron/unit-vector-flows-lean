module

import JainFirst.Native.BlockF2PairedPrincipalBounds
import JainFirst.Native.BlockF2TailCornerFrame
import JainFirst.Native.BlockF2GeometricEndFrames
import JainFirst.Native.BlockF2CoordinateChangeEstimates
import JainFirst.Native.BlockF2LocalFrameTransport

/-!
# Axiom audit for the geometric block tail frames
-/

/--
info: 'JainFirst.Native.Slice.Block.norm_stripPairedPrincipalFrame_sub_id_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_stripPairedPrincipalFrame_sub_id_le

/--
info: 'JainFirst.Native.Slice.Block.norm_stripPairedPrincipalFrame_jet_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_stripPairedPrincipalFrame_jet_le

/--
info: 'JainFirst.Native.Slice.Block.stripFibreMap_isInvertible_and_bound_of_norm_sub_id_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreMap_isInvertible_and_bound_of_norm_sub_id_le_half

/--
info: 'JainFirst.Native.Slice.Block.norm_fderiv_stripFibreMap_inverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_fderiv_stripFibreMap_inverse_le

/--
info: 'JainFirst.Native.Slice.Block.exists_closed_stripCornerFrame_of_principal_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_closed_stripCornerFrame_of_principal_decay

/--
info: 'JainFirst.Native.Slice.Block.exists_normalized_blockEndChart_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_normalized_blockEndChart_frames

/--
info: 'JainFirst.Native.Slice.Block.stripFibreCRCorrection_pullbackZerothOrder_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreCRCorrection_pullbackZerothOrder_eq_zero

/--
info: 'JainFirst.Native.Slice.Block.norm_stripPullbackZerothOrder_le_expDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_stripPullbackZerothOrder_le_expDecay

/--
info: 'JainFirst.Native.Slice.Block.norm_fderiv_stripFibre_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_fderiv_stripFibre_comp_le

/--
info: 'JainFirst.Native.Slice.Block.BlockStripLocalCornerFrame.exists_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.BlockStripLocalCornerFrame.exists_transport
