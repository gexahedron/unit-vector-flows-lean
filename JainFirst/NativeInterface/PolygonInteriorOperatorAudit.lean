module

import JainFirst.NativeInterface.PolygonWeightedCokernel
import JainFirst.NativeInterface.PolygonWeakJet
import JainFirst.NativeInterface.PolygonEuclideanJetInverse
import JainFirst.NativeInterface.PolygonInteriorTestAction
import JainFirst.NativeInterface.PolygonHamiltonianSectionDirection
import JainFirst.NativeInterface.PolygonSourceInterior

/-! Axiom guards for the literal weighted polygon jets and interior operators. -/

/-- info: 'JainFirst.NativeInterface.polygonMeasure_eq_withDensity_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonMeasure_eq_withDensity_disc

/-- info: 'JainFirst.NativeInterface.sigmaFinite_polygonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.sigmaFinite_polygonMeasure

/-- info: 'JainFirst.NativeInterface.polygonMeasure_pos_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonMeasure_pos_of_open

/-- info: 'JainFirst.NativeInterface.integral_polygonMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.integral_polygonMeasure_eq

/-- info: 'JainFirst.NativeInterface.memLp_polygonMeasure_memLpLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.memLp_polygonMeasure_memLpLoc

/-- info: 'JainFirst.NativeInterface.exists_polygonContinuousCokernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonContinuousCokernel

/-- info: 'JainFirst.NativeInterface.polygonEuclideanJetCoefficient_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonEuclideanJetCoefficient_weightedJet

/-- info: 'JainFirst.NativeInterface.weightedSlots_polygonEuclideanJetCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.weightedSlots_polygonEuclideanJetCoefficient

/-- info: 'JainFirst.NativeInterface.exists_polygonWindowRawJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonWindowRawJet

/-- info: 'JainFirst.NativeInterface.polygonW1p_hasWeakFDeriv_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonW1p_hasWeakFDeriv_window

/-- info: 'JainFirst.NativeInterface.exists_polygonW1p_testJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonW1p_testJet

/-- info: 'JainFirst.NativeInterface.polygonInteriorPrincipalFactor_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonInteriorPrincipalFactor_isInvertible

/-- info: 'JainFirst.NativeInterface.polygonTubePrincipal_weightedJet_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonTubePrincipal_weightedJet_center

/-- info: 'JainFirst.NativeInterface.fderiv_polygonWindowCoefficient_vertical_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonWindowCoefficient_vertical_zero

/-- info: 'JainFirst.NativeInterface.fderiv_polygonSpatialSection_center_map_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonSpatialSection_center_map_ae

/-- info: 'JainFirst.NativeInterface.exists_polygonSpatialSection_center_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonSpatialSection_center_test

/-- info: 'JainFirst.NativeInterface.polygonHamiltonianParameterDerivative_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonHamiltonianParameterDerivative_ae

/-- info: 'JainFirst.NativeInterface.mapsTo_polygonTransport_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.mapsTo_polygonTransport_openDisc

/-- info: 'JainFirst.NativeInterface.fderiv_polygonTransport_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonTransport_det_ne_zero
