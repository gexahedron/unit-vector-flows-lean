module

public import JainFirst.Unconditional.Polygon.Spec.Summary
public import JainFirst.Unconditional.Polygon.Spec.SelectedSeed

/-!
# Axiom audit for the selected-geometry specification packages (gate2-spec, gate2-pairs, gate2-unary, v1.4)

Definitions, the spec fields proved for `D⋆ a`, the v1.3 pair regularity reduction, decoration
invariance on torus label paths and the named facts for Gates 3, 6, 7.
-/

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_eq

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_pairData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_pairData

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_pairEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_pairEnds

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_disjointZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_disjointZero

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_finiteGenerators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_finiteGenerators

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_edgeSelfNonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_edgeSelfNonempty

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_perturbationCoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_perturbationCoherence

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_boundaryStructureAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_boundaryStructureAt

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_directSpecPremises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_directSpecPremises

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometrySpec_of_open_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometrySpec_of_open_fields

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_roundNeighborhoods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_roundNeighborhoods

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_indexParityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_indexParityAcceptance

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_not_heightAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_not_heightAt

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_disjoint

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_pairData_torus_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_pairData_torus_eq

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_torus_structure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_torus_structure

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_vertexSelf_hamiltonian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_vertexSelf_hamiltonian

/--
info: 'JainFirst.Unconditional.Polygon.exists_unit_mulVec_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exists_unit_mulVec_eq_self

/--
info: 'JainFirst.Unconditional.Polygon.directSpecPremises_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.directSpecPremises_of_spec

/--
info: 'JainFirst.Unconditional.Polygon.directCountPremises_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.directCountPremises_of_spec

/--
info: 'JainFirst.Unconditional.Polygon.exponentialChordAsymptotics_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exponentialChordAsymptotics_mono

/--
info: 'JainFirst.Unconditional.Polygon.chordDecayAcceptance_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.chordDecayAcceptance_mono

/--
info: 'JainFirst.Unconditional.Polygon.exists_heightWeightFacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exists_heightWeightFacts

/--
info: 'JainFirst.Unconditional.Polygon.selectedWeight_heightWeightFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedWeight_heightWeightFacts

/--
info: 'JainFirst.Unconditional.Polygon.spatialChartAt_surjective_of_stripRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.spatialChartAt_surjective_of_stripRegular

/--
info: 'JainFirst.Unconditional.Polygon.pairRegularityAcceptance_of_spatialSurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.pairRegularityAcceptance_of_spatialSurjective

/--
info: 'JainFirst.Unconditional.Polygon.selectedWeight_endModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedWeight_endModels

/--
info: 'JainFirst.Unconditional.Polygon.selectedVertexChoice_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedVertexChoice_data

/--
info: 'JainFirst.Unconditional.Polygon.selectedRelativePair_spatialSurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedRelativePair_spatialSurjective

/--
info: 'JainFirst.Unconditional.Polygon.spatialChartAt_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.spatialChartAt_of_eq

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_spatialSurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_spatialSurjective

/--
info: 'JainFirst.Unconditional.Polygon.relativeVertexChoice_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.relativeVertexChoice_regular

/--
info: 'JainFirst.Unconditional.Polygon.selectedVertexChoice_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedVertexChoice_regular

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_vertexSelf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_vertexSelf

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_edgeSelf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_edgeSelf

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_hamiltonian

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_ends

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_freezeSmooth_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_freezeSmooth_ends

/--
info: 'JainFirst.Unconditional.Polygon.heightPair_spatialFredholmChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.heightPair_spatialFredholmChart

/--
info: 'JainFirst.Unconditional.Polygon.heightPair_regularityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.heightPair_regularityAcceptance

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_heightAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance_of_heightAt

/--
info: 'JainFirst.Unconditional.Polygon.heightStripRegularity_of_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.heightStripRegularity_of_disjoint

/--
info: 'JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedPair_regularityAcceptance

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_pairRegularityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_pairRegularityAcceptance

/--
info: 'JainFirst.Unconditional.Polygon.blockPolygonFamily_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.blockPolygonFamily_reindex

/--
info: 'JainFirst.Unconditional.Polygon.blockPolygonFamily_eq_of_pairTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.blockPolygonFamily_eq_of_pairTable

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_polygonData_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_polygonData_reindex

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_expand_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_expand_reindex

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_polygonData_eq_of_pairTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_polygonData_eq_of_pairTable

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_expand_heq_of_pairTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_expand_heq_of_pairTable

/--
info: 'JainFirst.Unconditional.Polygon.pairTable_selectedPair_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.pairTable_selectedPair_torus

/--
info: 'JainFirst.Unconditional.Polygon.selectedGeometry_decorationInvariance_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedGeometry_decorationInvariance_torus

/--
info: 'JainFirst.Unconditional.Polygon.selectedSeedWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedSeedWeight_pos

/--
info: 'JainFirst.Unconditional.Polygon.selectedSeedField_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedSeedField_dense

/--
info: 'JainFirst.Unconditional.Polygon.selectedSeedCoefficient_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedSeedCoefficient_single
