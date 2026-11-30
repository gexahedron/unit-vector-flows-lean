module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedCoreSmooth
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetractionSmooth
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedAmbientSmooth
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndDisplacementEnergy
public import JainFirst.Floer.V4.PolygonCharts.ConformalEndIntegrability
public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonAmbientHamiltonian
public import JainFirst.Floer.V4.PolygonCharts.SphereProductPolygonCompactEnergy
public import JainFirst.Floer.V4.PolygonCharts.HalfStripLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndPositiveLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndNegativeLongitudinalLp
public import JainFirst.NativeInterface.PolygonPhysicalWeakCoefficients
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipLongitudinal

/-! Axiom guards for the native polygon energy and the actual ambient
Hamiltonian coefficient on its compact support. -/

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_harmonicBlockSeedPhysicalSlot_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_harmonicBlockSeedPhysicalSlot_retract

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_harmonicBlockSeedRetractionSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_harmonicBlockSeedRetractionSlot

/-- info: 'JainFirst.NativeInterface.V2.exists_harmonicBlockSeedAmbientSlotDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_harmonicBlockSeedAmbientSlotDomain

/-- info: 'JainFirst.Floer.V4.memLp_two_graphPolygon_end_longitudinalDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_two_graphPolygon_end_longitudinalDifference

/-- info: 'JainFirst.Floer.integrableOn_stripConformal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.integrableOn_stripConformal_iff

/-- info: 'JainFirst.Floer.PolygonData.integrableEnergy_of_core_and_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.integrableEnergy_of_core_and_ends

/-- info: 'JainFirst.Floer.V4.contDiffOn_sphereProductPolygonAmbientHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_sphereProductPolygonAmbientHamiltonian

/-- info: 'JainFirst.Floer.V4.sphereProductPolygonAmbientHamiltonian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductPolygonAmbientHamiltonian_eq

/-- info: 'JainFirst.Floer.V4.integrableOn_sphereProductPolygon_energy_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.integrableOn_sphereProductPolygon_energy_compact

/-- info: 'JainFirst.Floer.V4.memLp_halfStrip_longitudinal_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_halfStrip_longitudinal_of_exp_decay

/-- info: 'JainFirst.Floer.V4.memLp_polygonEnd_longitudinal_of_chartDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_polygonEnd_longitudinal_of_chartDecay

/-- info: 'JainFirst.Floer.V4.memLp_polygonEnd_positive_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_polygonEnd_positive_longitudinal

/-- info: 'JainFirst.Floer.V4.memLp_polygonEnd_negative_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.memLp_polygonEnd_negative_longitudinal

/-- info: 'JainFirst.NativeInterface.contDiffOn_polygonPhysicalWeakRHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_polygonPhysicalWeakRHS

/-- info: 'JainFirst.Floer.V4.exists_reclip_endFeatureLongitudinal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_reclip_endFeatureLongitudinal_bound
