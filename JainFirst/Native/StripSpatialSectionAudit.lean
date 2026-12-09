module

public import JainFirst.Native.StripSpatialSection

/-! Public-import axiom checks for the actual spatial nonlinear construction. -/

/--
info: 'JainFirst.Native.StripAnalysis.stripSpatialSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripSpatialSection_ae

/--
info: 'JainFirst.Native.StripAnalysis.stripSpatialSection_smoothCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripSpatialSection_smoothCore

/--
info: 'JainFirst.Native.StripAnalysis.stripSpatialLinearization_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripSpatialLinearization_ae

/--
info: 'JainFirst.Native.StripAnalysis.stripSpatialLinearization_eq_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripSpatialLinearization_eq_raw

/--
info: 'JainFirst.Native.StripAnalysis.contDiffOn_stripSpatialSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.contDiffOn_stripSpatialSection

/--
info: 'JainFirst.Native.StripAnalysis.hasFDerivAt_stripSpatialSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.hasFDerivAt_stripSpatialSection_zero
