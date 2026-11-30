module

import JainFirst.Floer.AffineSewnPolygonPairStructures
import JainFirst.Floer.SinglePuncturePairStructures

/-! Guarded checks for the actual pair-dependent structures on marked and sewn polygons. -/

/-- info: 'JainFirst.Floer.compatibleStructureBlend_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.compatibleStructureBlend_contMDiffAt

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.polygonDataWithPairStructures_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.polygonDataWithPairStructures_matchesEnds

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.polygonDataWithPairStructures_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.polygonDataWithPairStructures_boundary

/-- info: 'JainFirst.Floer.StableEndHamiltonians.RadialEnds.singlePuncturePolygonData_matchesEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StableEndHamiltonians.RadialEnds.singlePuncturePolygonData_matchesEnd

/-- info: 'JainFirst.Floer.StableEndHamiltonians.RadialEnds.singlePuncturePolygonData_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StableEndHamiltonians.RadialEnds.singlePuncturePolygonData_boundary

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_root

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_child

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.marginSewnPairStructure_smooth

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.exists_marginSewnPolygonWithPairStructures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.exists_marginSewnPolygonWithPairStructures
