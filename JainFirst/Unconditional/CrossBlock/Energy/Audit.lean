module

public import JainFirst.Unconditional.CrossBlock.Energy.Selection
public import JainFirst.Unconditional.CrossBlock.Energy.PairReduction
public import JainFirst.Unconditional.CrossBlock.Energy.PairAreaDisc
public import JainFirst.Unconditional.CrossBlock.Energy.PairMonotoneDiscs

/-!
# Axiom audit of the chain-index results

Action `cross-block-bubbles--relative-chain-energy-index`: the per-strip index formula, the closed source-minus-chain
class, the chain index identity `levelIndex u - chainIndex c = C.maslov (closedChainClass u c)` and the reduction of
`RelativeChainEnergyIndex` to the energy statement depend only on the three standard axioms. The energy statement
itself is a hypothesis of `relativeChainEnergyIndex_of_chainEnergy`; it is not proved.

Energy half (agent cb-energy2): the per-label energy readback, the actual area character `pairArea` of the pair,
the readback `u.energy = pairArea u.polygonClass`, the chain energy difference as the area of the closed class,
and the reduction of `RelativeChainEnergyIndex` to `PairMonotone` (monotonicity of the pair on closed classes,
a hypothesis, not proved), also depend only on the three standard axioms.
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

/--
info: 'JainFirst.Unconditional.CrossBlock.strip_areaEvaluationFamily_eq_energy_sub_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.strip_areaEvaluationFamily_eq_energy_sub_hamiltonian

/--
info: 'JainFirst.Unconditional.CrossBlock.labelledHomotopic_cappedJoin_compactStripSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.labelledHomotopic_cappedJoin_compactStripSquare

/--
info: 'JainFirst.Unconditional.CrossBlock.areaEvaluationFamily_labelledSquare_eq_setIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.areaEvaluationFamily_labelledSquare_eq_setIntegral

/--
info: 'JainFirst.Unconditional.CrossBlock.pairArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.pairArea

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_pairEndChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_pairEndChart

/--
info: 'JainFirst.Unconditional.CrossBlock.strip_energy_eq_pairArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.strip_energy_eq_pairArea

/--
info: 'JainFirst.Unconditional.CrossBlock.chainEnergy_sub_eq_pairArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainEnergy_sub_eq_pairArea

/--
info: 'JainFirst.Unconditional.CrossBlock.chainEnergy_eq_pi_maslov_of_pairMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainEnergy_eq_pi_maslov_of_pairMonotone

/--
info: 'JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_pairMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_pairMonotone

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_selection_relativeChainEnergyIndex_of_pairMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_selection_relativeChainEnergyIndex_of_pairMonotone

/--
info: 'JainFirst.Unconditional.CrossBlock.polygonClass_eq_zero_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.polygonClass_eq_zero_of_stationary

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_eq_zero_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_eq_zero_of_stationary

/--
info: 'JainFirst.Unconditional.CrossBlock.pairArea_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.pairArea_disc

/--
info: 'JainFirst.Unconditional.CrossBlock.cylinderAmbient_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.cylinderAmbient_simplyConnected

/--
info: 'JainFirst.Unconditional.CrossBlock.pairArea_disc_eq_pairDiscArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.pairArea_disc_eq_pairDiscArea

/--
info: 'JainFirst.Unconditional.CrossBlock.pairMonotone_iff_pairDiscMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.pairMonotone_iff_pairDiscMonotone

/--
info: 'JainFirst.Unconditional.CrossBlock.pairMonotone_of_pairDiscMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.pairMonotone_of_pairDiscMonotone

/--
info: 'JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_pairDiscMonotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_pairDiscMonotone
