module

public import JainFirst.Native.StripNonlinearSection

/-! Standard axiom checks for the literal nonlinear strip section. -/

/--
info: 'JainFirst.Native.Slice.Block.stripRawDs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripRawDs

/--
info: 'JainFirst.Native.Slice.Block.stripRawDt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripRawDt

/--
info: 'JainFirst.Native.Slice.Block.stripConstantPrincipal_eq_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripConstantPrincipal_eq_raw

/--
info: 'JainFirst.Native.Slice.Block.stripNonlinearSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripNonlinearSection

/--
info: 'JainFirst.Native.Slice.Block.stripNonlinearSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripNonlinearSection_ae

/--
info: 'JainFirst.Native.Slice.Block.stripNonlinearSection_smoothCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripNonlinearSection_smoothCore

/--
info: 'JainFirst.Native.Slice.Block.contDiffOn_stripNonlinearSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.contDiffOn_stripNonlinearSection

/--
info: 'JainFirst.Native.Slice.Block.hasFDerivAt_stripNonlinearSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.hasFDerivAt_stripNonlinearSection_zero
