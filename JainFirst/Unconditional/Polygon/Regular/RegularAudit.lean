module

public import JainFirst.Unconditional.Polygon.Regular.Acceptance
public import JainFirst.Unconditional.Polygon.Regular.Node

/-!
# Axiom audit for node `polygon-regularity` (agent polyreg)

Countable native cover (PR-1), residual regularity by Banach Sard–Smale (PR-2), regular zeros of the
literal native sections at generic parameters and the local dimension of their zero sets (PR-3),
the assembled node statement with coherence and the frozen pair regularity (PR-4), and the consumer
adapter to `Orbit.SelectedZeroRegular` (PR-5, conditional on the centre parity).
-/

/--
info: 'JainFirst.Unconditional.Polygon.Regular.selectedPolygonRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.selectedPolygonRegularity

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_coherent_selectedPolygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_coherent_selectedPolygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.selectedPolygonRegularAt_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.selectedPolygonRegularAt_dimension

/--
info: 'JainFirst.Unconditional.Polygon.Regular.selectedZeroRegular_of_polygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.selectedZeroRegular_of_polygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.stableOrbitLaw_of_polygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.stableOrbitLaw_of_polygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.stableOrbitLaw_of_mem_selectedRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.stableOrbitLaw_of_mem_selectedRegular

/--
info: 'JainFirst.Unconditional.Polygon.Regular.residual_selectedPolygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.residual_selectedPolygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.dense_selectedPolygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.dense_selectedPolygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_selectedPolygonRegularAt_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_selectedPolygonRegularAt_mem

/--
info: 'JainFirst.Unconditional.Polygon.Regular.NativeCover.regularNear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.NativeCover.regularNear

/--
info: 'JainFirst.Unconditional.Polygon.Regular.NativeCover.selectedPolygonRegularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.NativeCover.selectedPolygonRegularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.NativeCover.regularZero_of_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.NativeCover.regularZero_of_covers

/--
info: 'JainFirst.Unconditional.Polygon.Regular.CentredChart.regularZero_of_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.CentredChart.regularZero_of_covers

/--
info: 'JainFirst.Unconditional.Polygon.Regular.NativeCover.residual_regularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.NativeCover.residual_regularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.nonempty_nativeCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.nonempty_nativeCover

/--
info: 'JainFirst.Unconditional.Polygon.Regular.residual_regularParameters_of_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.residual_regularParameters_of_universal

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_nativeCover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_nativeCover

/--
info: 'JainFirst.Unconditional.Polygon.Regular.centredChart_coversNearby' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.centredChart_coversNearby

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.exists_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.exists_chart

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.not_accPt_of_index_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.not_accPt_of_index_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.accPt_of_index_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.accPt_of_index_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.index_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.index_eq

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.finrank_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.finrank_ker

/--
info: 'JainFirst.Unconditional.Polygon.Regular.RegularZero.hasStrictFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.RegularZero.hasStrictFDerivAt

/-! ### Quotient-chart realization at regular parameters (agent polyreg2) -/

/--
info: 'JainFirst.NativeInterface.V2.PolygonChart.realized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.PolygonChart.realized_iff

/--
info: 'JainFirst.NativeInterface.V2.polygonRegularityAcceptance_of_exceptParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.polygonRegularityAcceptance_of_exceptParity

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_goodRecovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_goodRecovery

/--
info: 'JainFirst.Unconditional.Polygon.Regular.eventually_transport_dist_lt_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.eventually_transport_dist_lt_at

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_invNormalizer_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_invNormalizer_formula

/--
info: 'JainFirst.Unconditional.Polygon.Regular.arg_invNormalizer_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.arg_invNormalizer_sub

/--
info: 'JainFirst.Unconditional.Polygon.Regular.invNormalizerRatio_mem_slitPlane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.invNormalizerRatio_mem_slitPlane

/--
info: 'JainFirst.Unconditional.Polygon.Regular.eventually_normalizer_expand_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.eventually_normalizer_expand_close

/--
info: 'JainFirst.Unconditional.Polygon.Regular.moduliPoint_normalizedSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.moduliPoint_normalizedSolution

/--
info: 'JainFirst.Unconditional.Polygon.Regular.eq_of_moduliPoint_eq_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.eq_of_moduliPoint_eq_normalized

/--
info: 'JainFirst.Unconditional.Polygon.Regular.continuousAt_normalizedSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.continuousAt_normalizedSolution

/--
info: 'JainFirst.Unconditional.Polygon.Regular.goodCoversNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.goodCoversNear

/--
info: 'JainFirst.Unconditional.Polygon.Regular.GoodCover.residual_regularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.GoodCover.residual_regularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_goodQuotientChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_goodQuotientChart

/--
info: 'JainFirst.Unconditional.Polygon.Regular.realizedExceptParity_of_parametricSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.realizedExceptParity_of_parametricSection

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_goodRealizedChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_goodRealizedChart

/--
info: 'JainFirst.Unconditional.Polygon.Regular.goodCover_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.goodCover_charts

/--
info: 'JainFirst.Unconditional.Polygon.Regular.mem_selectedRegular_of_regularAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.mem_selectedRegular_of_regularAt

/--
info: 'JainFirst.Unconditional.Polygon.Regular.selectedRegularExceptParity_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.selectedRegularExceptParity_residual

/--
info: 'JainFirst.Unconditional.Polygon.Regular.polygonRegularity_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.polygonRegularity_node

/--
info: 'JainFirst.Unconditional.Polygon.Regular.exists_coherent_regularExceptParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.exists_coherent_regularExceptParity

/--
info: 'JainFirst.Unconditional.Polygon.Regular.selectedRegular_residual_of_centreParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.selectedRegular_residual_of_centreParity

/--
info: 'JainFirst.Unconditional.Polygon.Regular.coherentRegularityAcceptance_of_centreParity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Regular.coherentRegularityAcceptance_of_centreParity
