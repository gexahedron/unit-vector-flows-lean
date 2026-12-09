module

public import JainFirst.Unconditional.Final.SelectedIntersection

/-!
# Axiom audit for the weighted Lagrangian intersection on the selected data

`selectedGeometry_intersection_of_mixed_nontrivial` has no hypothesis on the geometry: the
disjoint-pair Hamiltonian comparison is proved for the selected geometry at every seed parameter.
-/

/-- info: 'JainFirst.Unconditional.Final.intersection_of_mixed_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.intersection_of_mixed_nontrivial

/-- info: 'JainFirst.Unconditional.Final.selectedGeometry_intersection_of_mixed_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Final.selectedGeometry_intersection_of_mixed_nontrivial
