module

public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary

/-!
# Axiom audit of package B of node `ordinary-stage-data` (base stage and round boundary)

Every public theorem of `BaseStage.lean` and `RoundBoundary.lean` depends only on the three
standard axioms. The four interface statements discharged here are `RoundBoundaryData`
(`roundBoundaryData`), `BaseHamiltonian` (`baseHamiltonian`), `BaseComplexStructure`
(`baseComplexStructure`) and `BaseNonempty` (`baseNonempty`); none of them takes a hypothesis
beyond the interface statement.
-/

/-! ## `BaseStage.lean` -/

/--
info: 'JainFirst.Unconditional.OrdinaryStage.baseHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.baseHamiltonian

/--
info: 'JainFirst.Unconditional.OrdinaryStage.baseComplexStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.baseComplexStructure

/--
info: 'JainFirst.Unconditional.OrdinaryStage.localNativeChord_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.localNativeChord_nonempty

/--
info: 'JainFirst.Unconditional.OrdinaryStage.baseNonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.baseNonempty

/-! ## `RoundBoundary.lean` -/

/--
info: 'JainFirst.Unconditional.OrdinaryStage.trineCoordinateDiffeomorph_eq_triangleCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.trineCoordinateDiffeomorph_eq_triangleCoordinates

/--
info: 'JainFirst.Unconditional.OrdinaryStage.piData_structure_eq_potentialProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.piData_structure_eq_potentialProduct

/--
info: 'JainFirst.Unconditional.OrdinaryStage.vertexProductStripData_structure_eq_potentialProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.vertexProductStripData_structure_eq_potentialProduct

/--
info: 'JainFirst.Unconditional.OrdinaryStage.localRoundBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.localRoundBoundary

/--
info: 'JainFirst.Unconditional.OrdinaryStage.baseRoundBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.baseRoundBoundary

/--
info: 'JainFirst.Unconditional.OrdinaryStage.roundBoundaryData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.roundBoundaryData
