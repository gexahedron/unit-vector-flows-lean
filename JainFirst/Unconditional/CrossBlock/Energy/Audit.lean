module

public import JainFirst.Unconditional.CrossBlock.Energy.Selection

/-!
# Axiom audit of the chain-index results

Action `cross-block-bubbles--relative-chain-energy-index`: the per-strip index formula, the closed source-minus-chain
class, the chain index identity `levelIndex u - chainIndex c = C.maslov (closedChainClass u c)` and the reduction of
`RelativeChainEnergyIndex` to the energy statement depend only on the three standard axioms. The energy statement
itself is a hypothesis of `relativeChainEnergyIndex_of_chainEnergy`; it is not proved.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.StripEuclideanEndModel.exists_prescribedBoundaryAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.StripEuclideanEndModel.exists_prescribedBoundaryAngle

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_chordAngles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_chordAngles

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_chordSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_chordSquare

/--
info: 'JainFirst.Unconditional.CrossBlock.chordSquare_winding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chordSquare_winding

/--
info: 'JainFirst.Unconditional.CrossBlock.chordSquare_horizontalAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chordSquare_horizontalAngle

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_stripChordSquare_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_stripChordSquare_index

/--
info: 'JainFirst.Unconditional.CrossBlock.closedChainClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.closedChainClass

/--
info: 'JainFirst.Unconditional.CrossBlock.closedChainClass_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.closedChainClass_boundary

/--
info: 'JainFirst.Unconditional.CrossBlock.chainIndex_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainIndex_eq_maslov

/--
info: 'JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_chainEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_chainEnergy

/--
info: 'JainFirst.Unconditional.CrossBlock.uniformPairReadout_of_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.uniformPairReadout_of_selection

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_selection_chainIndex_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_selection_chainIndex_eq_maslov
