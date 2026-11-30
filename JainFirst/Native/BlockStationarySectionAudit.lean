module

public import JainFirst.Native.BlockStationarySection

/-! Axiom checks for actual full-state stationary regularity at all block chords. -/

/--
info: 'JainFirst.Native.Slice.Block.exists_block_stationarySectionChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.exists_block_stationarySectionChart

/--
info: 'JainFirst.Native.Slice.Block.exists_uniform_smallWeight_block_stationaryRegularity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.exists_uniform_smallWeight_block_stationaryRegularity

/--
info: 'JainFirst.Native.Slice.Block.exists_smallWeight_block_stationaryAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.exists_smallWeight_block_stationaryAcceptance
