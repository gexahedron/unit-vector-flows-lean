module

public import JainFirst.NativeInterface.V2.OneNodePlumbing
public import JainFirst.NativeInterface.V2.OneNodeRecovery

/-!
# Axiom checks for one-node plumbing

These are forward geometry results for two normalized triangles and one node.
Reverse recovery, general trees and coherent perturbation agreement remain separate.
-/

/--
info: 'JainFirst.NativeInterface.V2.oneNodeTree_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeTree_valid

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewing_treeConformalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewing_treeConformalLimit

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_representsVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_representsVertex

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_geometry

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_coordinates

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_covers

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_overlap

/--
info: 'JainFirst.NativeInterface.V2.oneNodeChildGauge_plumbing_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeChildGauge_plumbing_relation

/--
info: 'JainFirst.NativeInterface.V2.discAutomorphism_tendsto_away_from_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.discAutomorphism_tendsto_away_from_one

/--
info: 'JainFirst.NativeInterface.V2.oneNode_firstInput_rootClusters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNode_firstInput_rootClusters

/--
info: 'JainFirst.NativeInterface.V2.oneNode_firstInput_movingPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNode_firstInput_movingPuncture

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewing_recoversTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewing_recoversTree

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewing_positiveLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewing_positiveLimit

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewing_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewing_corner

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingPatch_overlap_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingPatch_overlap_thin
