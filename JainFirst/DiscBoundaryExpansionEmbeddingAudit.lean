module

public import JainFirst.DiscBoundaryExpansionEmbedding

/-! Axiom checks for the actual punctured-disc embedding and its range. -/

/--
info: 'JainFirst.DiscBoundaryExpansion.expandPoint_puncture_cluster' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.expandPoint_puncture_cluster

/--
info: 'JainFirst.DiscBoundaryExpansion.expandPoint_image_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.expandPoint_image_surface

/--
info: 'JainFirst.DiscBoundaryExpansion.expandPoint_injOn_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.expandPoint_injOn_surface

/--
info: 'JainFirst.DiscBoundaryExpansion.isEmbedding_expandedSourceMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.isEmbedding_expandedSourceMap

/--
info: 'JainFirst.DiscBoundaryExpansion.range_expandedSourceMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.range_expandedSourceMap
