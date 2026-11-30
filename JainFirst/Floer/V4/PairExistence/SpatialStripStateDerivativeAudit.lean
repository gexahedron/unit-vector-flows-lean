module

public import JainFirst.Floer.V4.PairExistence.SpatialStripStateDerivative

/-! Public-import checks for the exact derivative at noncentral native states. -/

/--
info: 'JainFirst.Analysis.boundedOpenComposition_eq_boundedRangeComposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.boundedOpenComposition_eq_boundedRangeComposition

/--
info: 'JainFirst.Analysis.hasFDerivAt_boundedOpenComposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.hasFDerivAt_boundedOpenComposition

/--
info: 'JainFirst.Analysis.exists_hasFDerivAt_spatialJetSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_hasFDerivAt_spatialJetSection

/--
info: 'JainFirst.Analysis.fderiv_spatialJetSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.fderiv_spatialJetSection_ae

/--
info: 'JainFirst.Analysis.fiberHadamardFactor_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.fiberHadamardFactor_fderiv_apply

/--
info: 'JainFirst.Native.StripAnalysis.fderiv_stripSpatialSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fderiv_stripSpatialSection_ae

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_ae
