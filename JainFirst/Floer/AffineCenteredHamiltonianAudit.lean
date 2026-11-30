module

import JainFirst.Floer.AffineCenteredAdditiveFamily
import JainFirst.Floer.AffineCenteredCutTopology
import JainFirst.Floer.AffineCenteredJointTopology
import JainFirst.Floer.AffineCenteredSourceRegions
import JainFirst.Floer.AffineSewingCompressionRecovery

/-! Axiom checks for the exact centered affine Hamiltonian construction on fixed trees. -/

/-- info: 'JainFirst.NativeInterface.V2.compressAffineSewingParameters_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.compressAffineSewingParameters_contDiff

/-- info: 'JainFirst.NativeInterface.V2.recoverAffineSewingParameters_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.recoverAffineSewingParameters_contDiffOn

/-- info: 'JainFirst.NativeInterface.V2.eventually_recoverAffineSewingParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.eventually_recoverAffineSewingParameters

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_neckCoordinate_on_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_neckCoordinate_on_fibre

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineMarginSewingParameters_inner_lt_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineMarginSewingParameters_inner_lt_outer

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredOverlap_hamiltonianForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredOverlap_hamiltonianForm

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_cover

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_overlap_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredImageRegion_overlap_adjacent

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily_openRegions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily_openRegions

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily_centeredSource_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCenteredCutFamily_centeredSource_iff

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_cover

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_open

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.compressedCenteredImageRegion_slice

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.rootedCollarRegion_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.rootedCollarRegion_telescope

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineTreeAdditiveHamiltonianForm_centeredImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineTreeAdditiveHamiltonianForm_centeredImage

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineTreeAdditiveHamiltonianForm_centeredPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineTreeAdditiveHamiltonianForm_centeredPullback

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.exists_affineTreeEndRadii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.exists_affineTreeEndRadii

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.compressedCenteredAdditiveForm_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.compressedCenteredAdditiveForm_smooth

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.compressedCenteredAdditiveForm_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.compressedCenteredAdditiveForm_pullback
