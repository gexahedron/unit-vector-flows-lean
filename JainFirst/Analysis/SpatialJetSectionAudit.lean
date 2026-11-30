module

public import JainFirst.Analysis.SpatialJetSection
public import JainFirst.Analysis.LocalHadamardFactor

/-! Public-import axiom checks for the actual spatial nonlinear construction. -/

/--
info: 'JainFirst.Analysis.isOpen_boundedCompositionDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.isOpen_boundedCompositionDomain

/--
info: 'JainFirst.Analysis.boundedOpenComposition_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.boundedOpenComposition_apply

/--
info: 'JainFirst.Analysis.contDiffOn_boundedOpenComposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffOn_boundedOpenComposition

/--
info: 'JainFirst.Analysis.openFeatureMultiplier_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.openFeatureMultiplier_ae

/--
info: 'JainFirst.Analysis.contDiffOn_openFeatureMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffOn_openFeatureMultiplier

/--
info: 'JainFirst.Analysis.spatialJetSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.spatialJetSection_ae

/--
info: 'JainFirst.Analysis.contDiffOn_spatialJetSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffOn_spatialJetSection

/--
info: 'JainFirst.Analysis.hasFDerivAt_spatialJetSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.hasFDerivAt_spatialJetSection_zero

/--
info: 'JainFirst.Analysis.fiberHadamardFactor_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.fiberHadamardFactor_zero

/--
info: 'JainFirst.Analysis.contDiffOn_fiberHadamardFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffOn_fiberHadamardFactor

/--
info: 'JainFirst.Analysis.sub_eq_fiberHadamardFactor_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.sub_eq_fiberHadamardFactor_apply

/--
info: 'JainFirst.Analysis.eq_fiberHadamardFactor_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.eq_fiberHadamardFactor_apply
