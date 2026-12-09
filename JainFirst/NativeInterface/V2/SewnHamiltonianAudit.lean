module

import JainFirst.NativeInterface.V2.CyclicCollarHamiltonian
import JainFirst.NativeInterface.V2.AffineFibreHamiltonianGluing

/-! Import-only axiom checks for actual collar and sewn-fibre Hamiltonian forms. -/

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarSewingGauge_neckForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarSewingGauge_neckForm

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarSewingFamily_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarSewingFamily_contDiffOn

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarSewingFamily_neckForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarSewingFamily_neckForm

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarNeckForm_endChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarNeckForm_endChart

/-- info: 'JainFirst.NativeInterface.V2.glueSewingHamiltonianForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.glueSewingHamiltonianForm

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineFibreHamiltonianForm_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineFibreHamiltonianForm_exists
