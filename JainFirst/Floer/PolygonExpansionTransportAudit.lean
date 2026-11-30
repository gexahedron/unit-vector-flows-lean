module

public import JainFirst.Floer.PolygonExpansionTransport

/-! Axiom checks for transport of an existing expanded source and stable descent. -/

/--
info: 'JainFirst.Floer.PolygonExpansion.pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonExpansion.pullback

/--
info: 'JainFirst.Floer.PolygonExpansion.pullback_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonExpansion.pullback_embed

/--
info: 'JainFirst.NativeInterface.V2.descendStablePolygonExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.descendStablePolygonExpansion
