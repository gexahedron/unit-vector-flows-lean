module

public import JainFirst.NativeInterface.PolygonValueTubeTransportRealization
public import JainFirst.NativeInterface.PolygonValueTubeTransportSobolev
public import JainFirst.NativeInterface.V2.GraphPolygonCollarSection

/-! Axiom audit for the physical moving polygon equation on the original weighted completion. -/

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualInput_constant_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualInput_constant_eq_native

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualFrozen_zero_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualFrozen_zero_eq_reference

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualFrozen_zero_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualFrozen_zero_linear

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualCoefficients_weighted_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualCoefficients_weighted_eq_native

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedMap_pullback_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedMap_pullback_eqOn

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedFrame

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedFrame_apply

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transported_tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transported_tubularChartRealization

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.hasMFDerivAt_transportedMap_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.hasMFDerivAt_transportedMap_direction

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transported_sobolevRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transported_sobolevRealization

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection_of_window

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection_of_collarSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonCompletedResidualSection_of_collarSolution
