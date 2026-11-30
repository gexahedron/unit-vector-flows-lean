module

import JainFirst.Floer.ConsecutiveBlockHamiltonians

/-! Axiom checks for the actual consecutive-block masks and Hamiltonian field. -/

/-- info: 'JainFirst.NativeInterface.V2.blockMask_width_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_width_lt

/-- info: 'JainFirst.NativeInterface.V2.blockMask_neighbor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_neighbor_lt

/-- info: 'JainFirst.NativeInterface.V2.blockMask_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_one

/-- info: 'JainFirst.NativeInterface.V2.blockMask_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_contDiffAt

/-- info: 'JainFirst.NativeInterface.V2.blockMask_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_affine

/-- info: 'JainFirst.NativeInterface.V2.blockHamiltonianForm_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockHamiltonianForm_family_smooth

/-- info: 'JainFirst.NativeInterface.V2.blockHamiltonianForm_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockHamiltonianForm_zeroBoundary

/-- info: 'JainFirst.NativeInterface.V2.blockHamiltonianForm_eq_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockHamiltonianForm_eq_neck

/-- info: 'JainFirst.NativeInterface.V2.blockHamiltonianForm_stableNormalizer_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockHamiltonianForm_stableNormalizer_pullback
