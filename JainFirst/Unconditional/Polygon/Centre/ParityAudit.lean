module

public import JainFirst.Unconditional.Polygon.Centre.SeedDegree
public import JainFirst.Unconditional.Polygon.Centre.SelectedCover
public import JainFirst.Unconditional.Polygon.Centre.SelectedCoverCharts

/-!
# Axiom audit for gate2-parity (degree transport, generic seed from universal chart coverage)
-/

/--
info: 'JainFirst.Floer.FloerGeometry.degree_cast_of_heq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FloerGeometry.degree_cast_of_heq

/--
info: 'JainFirst.NativeInterface.V2.blockSeedFamilyFloerGeometry_degree_heq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockSeedFamilyFloerGeometry_degree_heq

/--
info: 'JainFirst.Unconditional.Polygon.Centre.selectedGeometry_eq_seedFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.selectedGeometry_eq_seedFamily

/--
info: 'JainFirst.Unconditional.Polygon.Centre.selectedGeometry_degree_heq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.selectedGeometry_degree_heq

/--
info: 'JainFirst.Unconditional.Polygon.Centre.selectedGeneratorsSeedEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.selectedGeneratorsSeedEquiv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Centre.selectedGeometry_degree_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.selectedGeometry_degree_seed

/--
info: 'JainFirst.Unconditional.Polygon.Centre.SelectedUniversalChart.selectedZeroRegularAt_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.SelectedUniversalChart.selectedZeroRegularAt_of_covers

/--
info: 'JainFirst.Unconditional.Polygon.Centre.exists_selectedZeroRegular_of_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.exists_selectedZeroRegular_of_coverage

/--
info: 'JainFirst.Unconditional.Polygon.Centre.exists_selectedUniversalChart_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Centre.exists_selectedUniversalChart_at
