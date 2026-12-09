module

public import JainFirst.NativeInterface.PolygonTransportedWeakCR
public import JainFirst.NativeInterface.PolygonTransportedInteriorRegularity
public import JainFirst.NativeInterface.PolygonClosedWindowWeakJet
public import JainFirst.NativeInterface.PolygonTransportedWeakCRClosed
public import JainFirst.NativeInterface.PolygonConformalWeakEquation
public import JainFirst.NativeInterface.PolygonLocalFibreInverse
public import JainFirst.NativeInterface.PolygonValueTubeVertical
public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.V2.PolygonBoundarySource
public import JainFirst.NativeInterface.V2.PolygonBoundaryWeakSource
public import JainFirst.Floer.V4.PolygonCharts.SphereProductAmbientHamiltonianOperator
public import JainFirst.NativeInterface.V2.GraphPolygonHamiltonianParameterCoefficient
public import JainFirst.NativeInterface.PolygonAffineParameterSection
public import JainFirst.NativeInterface.PolygonAffineZerothCoefficient

/-! Axiom guards for the polygon half-plane coordinates and the affine
Hamiltonian operator on the original weighted completion. -/

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedValue_isWeakCauchyRiemannOn_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedValue_isWeakCauchyRiemannOn_openDisc

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedValue_smooth_interior_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedValue_smooth_interior_of_residual

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.comp_closedWindow_weakJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.comp_closedWindow_weakJet

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedValue_isWeakCauchyRiemannOn_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedValue_isWeakCauchyRiemannOn_surface

/-- info: 'JainFirst.NativeInterface.polygonConformalCR_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonConformalCR_read

/-- info: 'JainFirst.NativeInterface.weakCauchyRiemannOn_comp_conformal_closedWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.weakCauchyRiemannOn_comp_conformal_closedWindow

/-- info: 'JainFirst.NativeInterface.exists_fibreCoordinateLocalInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_fibreCoordinateLocalInverse

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.exists_vertical_of_tube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.exists_vertical_of_tube_eq

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_graphPolygonResidualInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_graphPolygonResidualInput

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualComplex_input_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualComplex_input_sq

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualPrincipal_input_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualPrincipal_input_eq

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.fderiv_fromOutputHalfPlane_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.fderiv_fromOutputHalfPlane_apply

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.exists_polygonBoundary_sourceHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.exists_polygonBoundary_sourceHalfPlane

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.fderiv_fromOutputHalfPlane_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.fderiv_fromOutputHalfPlane_det_ne_zero

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.weakCauchyRiemannOn_comp_polygonBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.weakCauchyRiemannOn_comp_polygonBoundary

/-- info: 'JainFirst.Floer.V4.contDiffOn_sphereProductAmbientHamiltonianOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_sphereProductAmbientHamiltonianOperator

/-- info: 'JainFirst.Floer.V4.sphereProductAmbientHamiltonianOperator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductAmbientHamiltonianOperator_eq

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_graphPolygonHamiltonianParameterCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_graphPolygonHamiltonianParameterCoefficient

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonHamiltonianParameterCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonHamiltonianParameterCoefficient_eq

/-- info: 'JainFirst.NativeInterface.polygonParameterOperator_surface_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonParameterOperator_surface_ae

/-- info: 'JainFirst.NativeInterface.fderiv_polygonParameterOperator_surface_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonParameterOperator_surface_ae

/-- info: 'JainFirst.NativeInterface.contDiffOn_polygonAffineParameterSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_polygonAffineParameterSection

/-- info: 'JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_parameter

/-- info: 'JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_state

/-- info: 'JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_zero

/-- info: 'JainFirst.NativeInterface.contDiffOn_polygonAffineFibreCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_polygonAffineFibreCoefficient

/-- info: 'JainFirst.NativeInterface.fderiv_polygonParameterOperator_center_map_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonParameterOperator_center_map_ae

