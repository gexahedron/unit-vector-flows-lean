module

public import JainFirst.Unconditional.DiscLimits.Identification
/-! # Axiom checks for the lane `disc_limits`

`RootedLimits` is the regression module of the re-rooting repair (not a blueprint action);
`Identification` is a COMPONENT of the blueprint action `face-list--disc-limits` (not the action). Every
public declaration of `JainFirst.Unconditional.DiscLimits` depends at most on `propext`, `Classical.choice`
and `Quot.sound`. Private and compiler-generated declarations are covered by the exhaustive scan
`AuditScan`. -/

/-! ### `JainFirst.Unconditional.DiscLimits.RootedLimits` -/

/-- info: 'JainFirst.Unconditional.DiscLimits.twoLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.twoLinked

/-- info: 'JainFirst.Unconditional.DiscLimits.twoLinked.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.twoLinked.eq_1

/-- info: 'JainFirst.Unconditional.DiscLimits.nodeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.nodeData

/-- info: 'JainFirst.Unconditional.DiscLimits.nodeData.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.nodeData.eq_1

/-- info: 'JainFirst.Unconditional.DiscLimits.nodeData_component_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.nodeData_component_swap

/-- info: 'JainFirst.Unconditional.DiscLimits.graphFlags_nodeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.graphFlags_nodeData

/-- info: 'JainFirst.Unconditional.DiscLimits.nodeData_valid_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.nodeData_valid_swap

/-- info: 'JainFirst.Unconditional.DiscLimits.nodeData_valid_swap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.nodeData_valid_swap_iff

/-- info: 'JainFirst.Unconditional.DiscLimits.exists_eq_twoLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.exists_eq_twoLinked

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_eq_of_eqvGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_eq_of_eqvGen

/-- info: 'JainFirst.Unconditional.DiscLimits.FullBuilding.rootEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.FullBuilding.rootEnds

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_mk

/-- info: 'JainFirst.Unconditional.DiscLimits.mk_ne_mk_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.mk_ne_mk_swap

/-- info: 'JainFirst.Unconditional.DiscLimits.ends_main_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.ends_main_ne_nil

/-- info: 'JainFirst.Unconditional.DiscLimits.ends_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.ends_disc

/-- info: 'JainFirst.Unconditional.DiscLimits.root_ends_zero_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.root_ends_zero_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.root_ends_ne_nil_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.root_ends_ne_nil_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.root_ne_disc_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.root_ne_disc_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.root_ne_sphere_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.root_ne_sphere_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_zero_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_zero_of_fullConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_zero_eq_output_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_zero_eq_output_of_fullConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_ne_nil_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_ne_nil_of_fullConverges

/-- info: 'JainFirst.Unconditional.DiscLimits.not_fullConverges_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.not_fullConverges_swap

/-- info: 'JainFirst.Unconditional.DiscLimits.fullConverges_not_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.fullConverges_not_swap

/-- info: 'JainFirst.Unconditional.DiscLimits.faceData_eq_nodeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.faceData_eq_nodeData

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceData

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceData_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceData_valid

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceParametrized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceParametrized

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_faceBuildingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_faceBuildingAt

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_rerootedFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_rerootedFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding_ne

/-- info: 'JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding_faceRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rerootedFaceBuilding_faceRealization

/-- info: 'JainFirst.Unconditional.DiscLimits.not_fullConverges_rerootedFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.not_fullConverges_rerootedFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.fullConverges_faceBuildingAt_not_rerooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.fullConverges_faceBuildingAt_not_rerooted

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_positiveFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_positiveFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.rootEnds_discFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.rootEnds_discFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.not_valid_of_breaking_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.not_valid_of_breaking_zero

/-- info: 'JainFirst.Unconditional.DiscLimits.reversedPositiveFaceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.reversedPositiveFaceData

/-- info: 'JainFirst.Unconditional.DiscLimits.reversedPositiveFaceData_not_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.reversedPositiveFaceData_not_valid

/-! ### `JainFirst.Unconditional.DiscLimits.Identification` -/

/-- info: 'JainFirst.Unconditional.DiscLimits.stage_mk_eq_stageDiscFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.stage_mk_eq_stageDiscFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.markRotation_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.markRotation_mark

/-- info: 'JainFirst.Unconditional.DiscLimits.markRotation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.markRotation.eq_1

/-- info: 'JainFirst.Unconditional.DiscLimits.class_eq_zero_of_stationaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.class_eq_zero_of_stationaryMap

/-- info: 'JainFirst.Unconditional.DiscLimits.trine_mk_eq_trineDiscFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.trine_mk_eq_trineDiscFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.base_mk_eq_stageDiscFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.base_mk_eq_stageDiscFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.markRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.markRotation

/-- info: 'JainFirst.Unconditional.DiscLimits.eqOn_normalizeMarked_markRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.eqOn_normalizeMarked_markRotation

/-- info: 'JainFirst.Unconditional.DiscLimits.reparametrizes_faceParametrized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.reparametrizes_faceParametrized

/-- info: 'JainFirst.Unconditional.DiscLimits.markPoint_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.markPoint_ne_zero

/-- info: 'JainFirst.Unconditional.DiscLimits.mk_nodeData_eq_discFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.mk_nodeData_eq_discFaceBuilding

/-- info: 'JainFirst.Unconditional.DiscLimits.energy_eq_zero_of_stationaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.energy_eq_zero_of_stationaryMap

/-- info: 'JainFirst.Unconditional.DiscLimits.mk_nodeData_eq_faceBuildingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscLimits.mk_nodeData_eq_faceBuildingAt
