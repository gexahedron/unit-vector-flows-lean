module

import JainFirst.Floer.MovingSewingHamiltonianConsistency
import JainFirst.Floer.SelectedSewingCompatibility
import JainFirst.Floer.SelectedHamiltonianBodySmoothness
import JainFirst.Floer.AffineWeightedHamiltonianProfiles

/-! Axiom checks for the selected moving sewing and finite affine blending interfaces. -/

/-- info: 'JainFirst.Floer.V4.componentHamiltonian_tendsto_of_movingSewingPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentHamiltonian_tendsto_of_movingSewingPatch

/-- info: 'JainFirst.NativeInterface.sewingCompatible_of_selected_component_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.sewingCompatible_of_selected_component_fields

/-- info: 'JainFirst.Floer.V3.SmoothDomainDependence.hamiltonianForm_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V3.SmoothDomainDependence.hamiltonianForm_contMDiffOn

/-- info: 'JainFirst.Floer.V3.SmoothDomainDependence.hamiltonianForm_withParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V3.SmoothDomainDependence.hamiltonianForm_withParameters

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.hamiltonianPlateaus_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.hamiltonianPlateaus_of_weighted

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.hamiltonianForm_tangent_eq_zero_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.hamiltonianForm_tangent_eq_zero_of_weighted
