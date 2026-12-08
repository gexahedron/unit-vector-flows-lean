module

public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Paper

/-! # Axiom checks for the lane `continuation_breaking_zero_readback`

Blueprint action `continuation-maps--breaking-native-zero-readback`. Every public declaration registered by the modules
`Generic`, `Retained` and `Paper` of `JainFirst.Unconditional.ContinuationBreakingZeroReadback` depends at most on
`propext`, `Classical.choice` and `Quot.sound`. Each guard records the exact message.
Private and compiler-generated declarations (internal names, matchers) are covered by the
exhaustive scan `AuditScan`. -/

/-! ### `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.physical_residual_of_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.physical_residual_of_restored

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.zeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.zeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.neg_offset_eq_neg_sectionMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.neg_offset_eq_neg_sectionMap_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.continuationNativeResidual_eq_zero_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.continuationNativeResidual_eq_zero_of_strip

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_iff_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_iff_of_core

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.mem_core_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.mem_core_of_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_core_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_core_ae

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.spatialSection_eq_neg_offset_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.spatialSection_eq_neg_offset_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.map_eq_of_stripMap_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.map_eq_of_stripMap_eqOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.instFactLeENNRealOfNat_jainFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.instFactLeENNRealOfNat_jainFirst

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_smooth_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_smooth_ae

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.ZeroReadback.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.family_sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.family_sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_native_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_native_eqOn

/-! ### `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactPositive_sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactPositive_sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactZeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingZeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.CompactZeroReadback.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingNegative_sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingNegative_sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactNegative_sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.compactNegative_sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.instFactLeENNRealOfNat_jainFirst_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.instFactLeENNRealOfNat_jainFirst_1

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingPositive_sectionMap_eq_zero_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.movingPositive_sectionMap_eq_zero_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.MovingZeroReadback

/-! ### `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Paper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.paperZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.paperZeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.retainedPaperFrames_zeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.retainedPaperFrames_zeroReadback

/-- info: 'JainFirst.Unconditional.ContinuationBreakingZeroReadback.PaperZeroReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingZeroReadback.PaperZeroReadback
