module

import JainFirst.Floer.SignedProjectiveBlockStructures
import JainFirst.Floer.AffineHarmonicBlockStructureGerms

/-! Axiom checks for the actual signed compatible structure on harmonic sewing patches. -/

/--
info: 'JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_exists_open_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_exists_open_smooth

/--
info: 'JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_eq_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_eq_positive

/--
info: 'JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_eq_of_readback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedProjectiveBlockStructure_eq_of_readback

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineHarmonicBlockStructure_signed_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineHarmonicBlockStructure_signed_germ
