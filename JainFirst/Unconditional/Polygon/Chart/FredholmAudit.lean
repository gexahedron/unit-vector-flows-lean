module

public import JainFirst.Unconditional.Polygon.Chart.CentreLocalization
public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
public import JainFirst.Unconditional.Polygon.Chart.OrbitLaw
public import JainFirst.Unconditional.Polygon.Chart.GenericSeed
public import JainFirst.Unconditional.Polygon.Chart.SelectedUniversal
public import JainFirst.Unconditional.Polygon.Chart.CentreFredholm

/-!
# Axiom audit for the gate2-fredholm chart packages

Centre localization of conjuncts 14 and 15, the realized selected native chart up to the centre
analysis (conjuncts 1 and 3), the orbit laws and the three count parities of endpoint row M2, and
the generic-parameter reduction (universal charts, Banach Sard–Smale).
-/

/--
info: 'JainFirst.Unconditional.Polygon.Chart.eventually_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.eventually_surjective

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_open_regular_of_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_open_regular_of_centre

/--
info: 'JainFirst.Unconditional.Polygon.Chart.derivativeRegularity_and_index_of_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.derivativeRegularity_and_index_of_centre

/--
info: 'JainFirst.Unconditional.Polygon.Chart.nativePolygonChart_sobolevRealization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.nativePolygonChart_sobolevRealization

/--
info: 'JainFirst.Unconditional.Polygon.Chart.realized_of_parametricSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.realized_of_parametricSection

/--
info: 'JainFirst.Unconditional.Polygon.Chart.selectedBranes_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.selectedBranes_support

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChart_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChart_realized

/--
info: 'JainFirst.Unconditional.Polygon.Chart.countParity_of_orbitLaws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.countParity_of_orbitLaws

/--
info: 'JainFirst.Unconditional.Polygon.Chart.unaryCountParity_of_unaryOrbitLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.unaryCountParity_of_unaryOrbitLaw

/--
info: 'JainFirst.Unconditional.Polygon.Chart.stableOrbitLaw_of_polygonRegularityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.stableOrbitLaw_of_polygonRegularityAcceptance

/--
info: 'JainFirst.Unconditional.Polygon.Chart.stableOrbitLaw_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.stableOrbitLaw_pullback

/--
info: 'JainFirst.Unconditional.Polygon.Chart.unaryOrbitLaw_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.unaryOrbitLaw_pullback

/--
info: 'JainFirst.Unconditional.Polygon.Chart.directCountParities_of_orbitLaws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.directCountParities_of_orbitLaws

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_open_universal_of_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_open_universal_of_centre

/--
info: 'JainFirst.Unconditional.Polygon.Chart.fderiv_slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.fderiv_slice_eq

/--
info: 'JainFirst.Unconditional.Polygon.Chart.dense_regularParameters_of_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.dense_regularParameters_of_universal

/--
info: 'JainFirst.Unconditional.Polygon.Chart.universal_of_parametricSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.universal_of_parametricSection

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_selectedUniversalChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_selectedUniversalChart

/--
info: 'JainFirst.Unconditional.Polygon.Chart.isFredholm_of_polygonEndModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.isFredholm_of_polygonEndModels

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChart_realized_of_endModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChart_realized_of_endModels

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_selectedUniversalChart_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_selectedUniversalChart_realized

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_regularParameter_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_regularParameter_of_cover

/--
info: 'JainFirst.Unconditional.Polygon.Chart.polygonW1p_secondCountableTopology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.polygonW1p_secondCountableTopology
