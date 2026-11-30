module

import JainFirst.Floer.AffineHarmonicMarkedReadback
import JainFirst.Floer.AffineHarmonicRadiusMonotonicity
import JainFirst.Floer.AffineMovingEndCharts
import JainFirst.Floer.AffineBodyCenteredTopology
import JainFirst.Floer.AffineCenteredFullEndCharts
import JainFirst.Floer.AffineTreePlateauCoordinates
import JainFirst.Floer.AffineStructurePlateaus

/-! Standard-axiom checks for the actual harmonic radii and affine transport infrastructure. -/

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.le_harmonicAffineEndRadii_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.le_harmonicAffineEndRadii_input

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_input_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_input_contDiffAt

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_input_div_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_input_div_tendsto

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_output_readback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.harmonicAffineEndRadii_output_readback_tendsto

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_readback_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_readback_mark

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyOutputMap_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyOutputMap_scale

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_framedCayley' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_framedCayley

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_readback_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_readback_mark

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_harmonicRadius_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_harmonicRadius_bounds

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chart_family_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chart_family_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.exists_affineCenteredFullEndCharts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.exists_affineCenteredFullEndCharts

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_parent_neckDifferential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_parent_neckDifferential

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_structure_eq_of_plateaus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_structure_eq_of_plateaus

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCenteredImageRegion_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCenteredImageRegion_open
