module

public import JainFirst.Unconditional.Polygon.Chart.NormalizedCut
public import JainFirst.Unconditional.Polygon.Chart.Slice
public import JainFirst.Unconditional.Polygon.Chart.NormalizedSlice
public import JainFirst.Unconditional.Polygon.Chart.NativeChart
public import JainFirst.Unconditional.Polygon.Chart.NativeChartSelected
public import JainFirst.Unconditional.Polygon.Chart.OrbitParity

/-!
# Axiom audit for the Gate 2 chart packages (gate2-chain)

Native polygon chart of the selected geometry: coordinate data (C1c), `C^∞` section (C1d) and
transported residual pinning (C1e), plus the cut-domain evidence for the normalized source.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Chart.not_realizes_of_harmonicNormalizedSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.not_realizes_of_harmonicNormalizedSource

/--
info: 'JainFirst.Unconditional.Polygon.Chart.harmonicNormalizedSource_domain_angle_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.harmonicNormalizedSource_domain_angle_zero

/--
info: 'JainFirst.Unconditional.Polygon.Chart.countParity_of_regularSliceRepresentatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.countParity_of_regularSliceRepresentatives

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_sliceChart_of_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_sliceChart_of_native

/--
info: 'JainFirst.Unconditional.Polygon.Chart.nativePolygonChart_realized_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.nativePolygonChart_realized_core

/--
info: 'JainFirst.Unconditional.Polygon.Chart.polygonChart_realized_of_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.polygonChart_realized_of_core

/--
info: 'JainFirst.Unconditional.Polygon.Chart.coreRealized_of_parametricSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.coreRealized_of_parametricSection

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_chartData_of_parametricSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_chartData_of_parametricSection

/--
info: 'JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChartData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.exists_selectedNativeChartData

/--
info: 'JainFirst.Unconditional.Polygon.Chart.index_eq_zero_of_isolated_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.index_eq_zero_of_isolated_zero

/--
info: 'JainFirst.Unconditional.Polygon.Chart.degree_parity_of_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.degree_parity_of_realized

/--
info: 'JainFirst.Unconditional.Polygon.Chart.countParity_of_polygonRegularityAcceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Chart.countParity_of_polygonRegularityAcceptance
