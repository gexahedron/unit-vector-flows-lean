module

public import JainFirst.NativeInterface.V2.GraphPolygonSeedCoefficient
public import JainFirst.NativeInterface.V2.GraphPolygonSeedWeightedReadback
public import JainFirst.NativeInterface.V2.BlockSeedPolygonCollarSolution
public import JainFirst.NativeInterface.V2.GraphPolygonClosedAffineRawCoefficients
public import JainFirst.NativeInterface.PolygonAffineCenteredRawJet
public import JainFirst.NativeInterface.PolygonSourceWeakRHS
public import JainFirst.NativeInterface.PolygonValueEndLimit
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonPositiveLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonNegativeLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonEndEnergy
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTransportedEnergy
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeEndLimit

/-! Check the actual graph polygon seed coefficient, original derivative, signed end limits and energy. -/

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_graphPolygonSeedParameterCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_graphPolygonSeedParameterCoefficient

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonSeedParameterCoefficient_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonSeedParameterCoefficient_eq_native

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonSeedParameterCoefficient_weighted_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonSeedParameterCoefficient_weighted_difference

/-- info: 'JainFirst.NativeInterface.V2.harmonicBlockCollarSolution_of_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicBlockCollarSolution_of_parameter

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonClosedAffineRawCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonClosedAffineRawCoefficients

/-- info: 'JainFirst.NativeInterface.fderiv_polygonAffineParameterSection_center_map_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonAffineParameterSection_center_map_ae

/-- info: 'JainFirst.NativeInterface.contDiffOn_polygonPhysicalWeakRHS_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_polygonPhysicalWeakRHS_of_transport

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.tendstoUniformlyOn_valueAt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.tendstoUniformlyOn_valueAt_end

/-- info: 'JainFirst.Floer.V4.memLp_roundGraphPolygon_positive_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_roundGraphPolygon_positive_longitudinal

/-- info: 'JainFirst.Floer.V4.memLp_roundGraphPolygon_negative_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_roundGraphPolygon_negative_longitudinal

/-- info: 'JainFirst.Floer.V4.memLp_graphPolygonSeed_end_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_graphPolygonSeed_end_longitudinal

/-- info: 'JainFirst.Floer.V4.integrableOn_sphereProductPolygon_end_energy_of_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.integrableOn_sphereProductPolygon_end_energy_of_longitudinal

/-- info: 'JainFirst.Floer.V4.integrableOn_sphereProductPolygon_energy_of_end_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.integrableOn_sphereProductPolygon_energy_of_end_longitudinal

/-- info: 'JainFirst.Floer.V4.integrableOn_graphPolygonTransported_energy_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.integrableOn_graphPolygonTransported_energy_of_reference

/-- info: 'JainFirst.Floer.V4.exists_graphPolygonTube_dist_le_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_graphPolygonTube_dist_le_displacement

/-- info: 'JainFirst.Floer.V4.tendstoUniformlyOn_graphPolygonTube_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.tendstoUniformlyOn_graphPolygonTube_end

