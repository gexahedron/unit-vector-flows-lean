module

public import JainFirst.Floer.ExplicitPolygonExpansion

/-! Axiom checks for existence of the actual initial expanded source in every arity. -/

/--
info: 'JainFirst.Floer.explicitPolygonExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.explicitPolygonExpansion

/--
info: 'JainFirst.Floer.polygonExpansion_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.polygonExpansion_nonempty

/--
info: 'JainFirst.Floer.explicitPolygonExpansion_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.explicitPolygonExpansion_embed
