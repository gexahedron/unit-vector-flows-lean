module

public import JainFirst.Unconditional.Polygon.Orbit.SelectedNormalize

/-!
# Axiom audit for the orbit packages (gate2-orbit)

Package 1: isolated orbit at a normalized representative ⇒ isolated chart zero ⇒ degree law;
continuity of the represented configurations at a chart zero; transport of native polygons along
conformal changes of domain and normalized representatives of the selected geometry; the
selected-geometry assembly of `Chart.StableOrbitLaw` from the named inputs.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.degree_law_of_isolated_transportedZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.degree_law_of_isolated_transportedZero

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.degree_eq_of_fixedIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.degree_eq_of_fixedIndex

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.continuousAt_cfg_of_transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.continuousAt_cfg_of_transported

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.dist_filledMap_le_of_transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.dist_filledMap_le_of_transported

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.exists_rotatedTube_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.exists_rotatedTube_close

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.exists_rotatedTube_close_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.exists_rotatedTube_close_of_bounded

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.polygonValueTube_map_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.polygonValueTube_map_close

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.polygonValueTube_map_close_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.polygonValueTube_map_close_at

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_expand_embed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_expand_embed

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selectedZeroRegular_of_centreRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selectedZeroRegular_of_centreRegular

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_of_selectedZeroRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_of_selectedZeroRegular

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_of_selectedCentreRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_of_selectedCentreRegular

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.derivative_comp_automorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.derivative_comp_automorphism

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.energyDensity_comp_automorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.energyDensity_comp_automorphism

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.polygonTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.polygonTransport

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_endChart_equivariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_endChart_equivariant

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.exists_normalized_configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.exists_normalized_configuration

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_normalizedRepresentatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_normalizedRepresentatives

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.stableOrbitLaw_selected
