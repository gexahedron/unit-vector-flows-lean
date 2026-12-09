module

public import JainFirst.NativeInterface.PolygonAffineInteriorTest
public import JainFirst.NativeInterface.PolygonBoundaryFeatureNeighborhood
public import JainFirst.NativeInterface.PolygonAffineRawReadback
public import JainFirst.NativeInterface.V2.PolygonBoundaryStableSource
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedPhysicalSlot
public import JainFirst.Floer.PolygonHamiltonianAffineResidual

/-! Axiom guards for the exact affine interior test and physical source reparametrization. -/

/-- info: 'JainFirst.NativeInterface.exists_polygonAffineParameterSection_center_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonAffineParameterSection_center_test

/-- info: 'JainFirst.NativeInterface.exists_polygonBoundaryFeatureNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonBoundaryFeatureNeighborhood

/-- info: 'JainFirst.NativeInterface.polygonAffineParameterSection_ae_of_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonAffineParameterSection_ae_of_surface

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.exists_polygonBoundary_sourceHalfPlane_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.exists_polygonBoundary_sourceHalfPlane_of_positive

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.weakCauchyRiemannOn_comp_polygonBoundary_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.weakCauchyRiemannOn_comp_polygonBoundary_of_positive

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.contDiffWithinAt_of_fromOutputHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.contDiffWithinAt_of_fromOutputHalfPlane

/-- info: 'JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_zero_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_zero_on_chart

/-- info: 'JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_clipped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_clipped_eq

/-- info: 'JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicBlockSeedPhysicalSlot_eq_native

/-- info: 'JainFirst.Floer.PolygonData.residualAlong_eq_add_of_hamiltonianSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.residualAlong_eq_add_of_hamiltonianSlots

