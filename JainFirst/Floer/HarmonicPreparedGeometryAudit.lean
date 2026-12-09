module

import JainFirst.Floer.HarmonicPreparedSmoothDomain
import JainFirst.Floer.HarmonicPreparedBoundary

/-! Axiom checks for the actual harmonic base geometry and its domain dependence. -/

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_perturbationCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_perturbationCore

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_stripEndGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_stripEndGerm

/-- info: 'JainFirst.NativeInterface.V2.stableNormalizer_harmonicCap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizer_harmonicCap_eq

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_hamiltonianPlateaus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_hamiltonianPlateaus

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_structurePlateaus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_structurePlateaus

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedStablePolygonData_chart

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_smoothDomainDependence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_smoothDomainDependence

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_boundaryNodeConsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_boundaryNodeConsistency

/-- info: 'JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_boundaryStructures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPreparedFloerGeometry_boundaryStructures
