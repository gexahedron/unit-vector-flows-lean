module

import JainFirst.Floer.PolygonArityInstallation
import JainFirst.Floer.LocallyFiniteHamiltonianBlend

/-! Axiom checks for the exact arity update and locally finite Hamiltonian blend. -/

/-- info: 'JainFirst.Floer.FloerGeometry.installPolygonArity_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FloerGeometry.installPolygonArity_degree

/-- info: 'JainFirst.Floer.FloerGeometry.installPolygonArity_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FloerGeometry.installPolygonArity_at

/-- info: 'JainFirst.Floer.FloerGeometry.installPolygonArity_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FloerGeometry.installPolygonArity_of_ne

/-- info: 'JainFirst.Floer.locallyFiniteWeightedBlend_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteWeightedBlend_eq

/-- info: 'JainFirst.Floer.locallyFiniteWeightedBlend_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteWeightedBlend_contMDiffOn

/-- info: 'JainFirst.Floer.locallyFiniteHamiltonianForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteHamiltonianForm_apply

/-- info: 'JainFirst.Floer.locallyFiniteHamiltonianForm_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteHamiltonianForm_contMDiffOn

/-- info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_locallyFiniteBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_locallyFiniteBlend
