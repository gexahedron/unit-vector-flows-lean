module

import JainFirst.Floer.AffineHarmonicFibrePairData
import JainFirst.Floer.AffineMovingHarmonicPolygonData

/-! Check the two actual harmonic polygon constructions. -/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.exists_affineCenteredHarmonicPolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.exists_affineCenteredHarmonicPolygonData

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.exists_compressedNormalizedHarmonicPolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.exists_compressedNormalizedHarmonicPolygonData
