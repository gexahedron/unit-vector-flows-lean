module

public import JainFirst.DiscBoundaryExpansionRadial

/-! Axiom checks for the explicit angular expansion and its interior bijection. -/

/--
info: 'JainFirst.DiscBoundaryExpansion.strictMono_angleMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.strictMono_angleMap

/--
info: 'JainFirst.DiscBoundaryExpansion.circleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.circleHomeomorph

/--
info: 'JainFirst.DiscBoundaryExpansion.continuousAt_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.continuousAt_radialMap

/--
info: 'JainFirst.DiscBoundaryExpansion.radialMap_bijOn_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscBoundaryExpansion.radialMap_bijOn_openDisc
