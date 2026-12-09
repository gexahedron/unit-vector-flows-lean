module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation

/-! Public-import checks for actual completed values and their weak equation. -/

/--
info: 'JainFirst.Native.StripAnalysis.boundedValue_ae_unweight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.boundedValue_ae_unweight

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue_ae

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue_hasWeakFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue_hasWeakFDeriv

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_zero_weakEquation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_zero_weakEquation
