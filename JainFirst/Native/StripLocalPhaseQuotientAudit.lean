module

import JainFirst.Native.StripLocalPhaseQuotient
import JainFirst.Native.StripAnalysis.SliceIndex

/-! Axiom audit for the native local translation quotient and slice index. -/

/-- info: 'JainFirst.Floer.compactStripShift_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.compactStripShift_finite

/-- info: 'JainFirst.Floer.continuous_compactStripShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.continuous_compactStripShift

/-- info: 'JainFirst.Floer.compactStripShift_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.compactStripShift_add

/-- info: 'JainFirst.Floer.dist_compactStripShift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.dist_compactStripShift_le

/-- info: 'JainFirst.Floer.Strip.compactStripShift_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.compactStripShift_eq_self_iff

/-- info: 'JainFirst.Floer.Strip.exists_dist_compactStripShift_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_dist_compactStripShift_ge

/-- info: 'JainFirst.Floer.Strip.exists_translation_small_of_closeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_translation_small_of_closeness

/-- info: 'JainFirst.Floer.Strip.longitudinalShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.longitudinalShift

/-- info: 'JainFirst.Floer.Strip.longitudinalShift_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.longitudinalShift_nonstationary

/-- info: 'JainFirst.NativeInterface.V2.continuous_shiftNativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.continuous_shiftNativeStrip

/-- info: 'JainFirst.NativeInterface.V2.isOpenMap_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.isOpenMap_stripPoint

/-- info: 'JainFirst.isOpenEmbedding_local_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.isOpenEmbedding_local_slice

/-- info: 'JainFirst.Floer.stripShiftIntegral_compactStripShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.stripShiftIntegral_compactStripShift

/-- info: 'JainFirst.NativeInterface.V2.exists_stripPhase_openSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_stripPhase_openSlice

/-- info: 'JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
