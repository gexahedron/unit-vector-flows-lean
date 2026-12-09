module

public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberSelectedRigidFiniteness

/-!
# Axiom audit of rigid finiteness on the selected regular cylindrical members

Action `cross-block-equation--rigid-finiteness` at the members selected for all-strip regularity (agent `cbei`).
`selectedStageRigidFinite` (rigid finiteness from `SelectedStageParameterRegular` alone) and
`select_originalPacket_regularCylindricalMembers_rigidFinite` (regularity, the energy–index identity and rigid
finiteness for the same selection windows and the same selected parameters) depend only on the three standard
axioms (enforced by `#guard_msgs`).
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.selectedStageRigidFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.selectedStageRigidFinite

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.select_originalPacket_regularCylindricalMembers_rigidFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.select_originalPacket_regularCylindricalMembers_rigidFinite
