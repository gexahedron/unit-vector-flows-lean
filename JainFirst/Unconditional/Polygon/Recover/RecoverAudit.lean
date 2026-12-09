module

public import JainFirst.Unconditional.Polygon.Recover.PolygonEndRate
public import JainFirst.Unconditional.Polygon.Recover.NativeCoverage
public import JainFirst.Unconditional.Polygon.Recover.TransportClose
public import JainFirst.Unconditional.Polygon.Recover.ValueField

public import JainFirst.Unconditional.Polygon.Recover.PolygonDecayMembership
public import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
public import JainFirst.Unconditional.Polygon.Recover.ChartSmallness
public import JainFirst.Unconditional.Polygon.Recover.Recovery
/-!
# Axiom audit for gate2-recover: package R2.1 (rate bookkeeping), spec v1.5, R4 assembly (intermediate),
  R2 steps (2a)-(2e), R3 smallness, R4 recovery for every native chart (coverage modulo centre parity)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_chord_halfStripRate_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_chord_halfStripRate_atTop

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_chord_halfStripRate_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_chord_halfStripRate_atBot

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_heightHalfStripRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_heightHalfStripRate

/--
info: 'JainFirst.Unconditional.Polygon.exists_heightEndRateFacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exists_heightEndRateFacts

/--
info: 'JainFirst.Unconditional.Polygon.selectedWeight_heightEndRateFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedWeight_heightEndRateFacts

/--
info: 'JainFirst.Unconditional.Polygon.selectedWeight_heightWeightFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.selectedWeight_heightWeightFacts

/--
info: 'JainFirst.Unconditional.Polygon.Recover.roundGraphPolygonEnd_decay_of_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.roundGraphPolygonEnd_decay_of_rate

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_selectedPolygonEnd_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_selectedPolygonEnd_rate

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedEnd_transport_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedEnd_transport_eq
/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.coversNear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.coversNear

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedLocalCoverage_of_nativeCharts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedLocalCoverage_of_nativeCharts

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedUniversalCoverage_of_nativeCharts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedUniversalCoverage_of_nativeCharts

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedNativeCharts_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedNativeCharts_of_forall

/--
info: 'JainFirst.Unconditional.Polygon.Recover.eventually_transport_dist_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.eventually_transport_dist_lt

/--
info: 'JainFirst.Unconditional.Polygon.Recover.eventually_transport_incl_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.eventually_transport_incl_lt

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_small_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_small_of_continuousOn

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_valueField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_valueField

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_polygonW1p_endPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_polygonW1p_endPart

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_polygonW1p_of_end_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_polygonW1p_of_end_decay

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_flowDifference_firstJet_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_flowDifference_firstJet_bound

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_selectedEndRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_selectedEndRate

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedEndRate_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedEndRate_transport

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_valueField_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_valueField_data

/--
info: 'JainFirst.Unconditional.Polygon.Recover.norm_fderivWithin_features_end_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.norm_fderivWithin_features_end_le

/--
info: 'JainFirst.Unconditional.Polygon.Recover.valueField_end_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.valueField_end_decay

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_norm_sub_le_of_quasilinearFeature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_norm_sub_le_of_quasilinearFeature

/--
info: 'JainFirst.Unconditional.Polygon.Recover.polygonAffineParameterSection_eq_quasilinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.polygonAffineParameterSection_eq_quasilinear

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_mem_spatialRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_mem_spatialRegion

/--
info: 'JainFirst.Unconditional.Polygon.Recover.exists_norm_sub_le_of_affineSection_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.exists_norm_sub_le_of_affineSection_zero

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.featureRead_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.featureRead_injective

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_mem_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_mem_region

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_norm_le_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_norm_le_of_zero

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selected_endChart_sides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selected_endChart_sides

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.recoversNear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.recoversNear

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedNativeCharts_of_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedNativeCharts_of_parity

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedLocalCoverage_of_nativeParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedLocalCoverage_of_nativeParity

/--
info: 'JainFirst.Unconditional.Polygon.Recover.selectedUniversalCoverage_of_nativeParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Recover.selectedUniversalCoverage_of_nativeParity
