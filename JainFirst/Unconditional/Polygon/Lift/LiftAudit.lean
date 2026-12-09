module

public import JainFirst.Unconditional.Polygon.Lift.PolygonChartInjective

/-!
# Axiom audit for the gate2-lift packages

Slice property of the normalized native source, injectivity of chart zeros modulo
reparametrization, isolated orbit ⇒ isolated chart zero, and the constructor of
`QuotientChartRealization` from continuity, injectivity and saturation openness.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Lift.polygonDomain_eq_of_puncture_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.polygonDomain_eq_of_puncture_eq

/--
info: 'JainFirst.Unconditional.Polygon.Lift.normalized_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.normalized_rigid

/--
info: 'JainFirst.Unconditional.Polygon.Lift.harmonicNormalizedSource_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.harmonicNormalizedSource_slice

/--
info: 'JainFirst.Unconditional.Polygon.Lift.slice_of_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.slice_of_conjugate

/--
info: 'JainFirst.Unconditional.Polygon.Lift.eventually_eq_of_isolated_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.eventually_eq_of_isolated_class

/--
info: 'JainFirst.Unconditional.Polygon.Lift.eq_of_map_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.eq_of_map_eqOn

/--
info: 'JainFirst.Unconditional.Polygon.Lift.eq_of_reparametrization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.eq_of_reparametrization

/--
info: 'JainFirst.Unconditional.Polygon.Lift.isolated_chartZero_of_isolated_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.isolated_chartZero_of_isolated_orbit

/--
info: 'JainFirst.Unconditional.Polygon.Lift.exists_quotientChartRealization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.exists_quotientChartRealization

/--
info: 'JainFirst.Unconditional.Polygon.Lift.isOpen_saturation_of_local_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.isOpen_saturation_of_local_coverage

/--
info: 'JainFirst.Unconditional.Polygon.Lift.moduliPoint_injective_of_transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.moduliPoint_injective_of_transported

/--
info: 'JainFirst.Unconditional.Polygon.Lift.moduliPoint_injective_of_polygonChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Lift.moduliPoint_injective_of_polygonChart
