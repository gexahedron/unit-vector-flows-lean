module

public import JainFirst.BubbleAnnulusEnergy
public import JainFirst.BubbleAnnulusGraph
public import JainFirst.BubbleHalfAnnulusEnergy

/-! Guarded axiom audit for the physical finite-neck estimates. -/

/-- info: 'JainFirst.StripCompactness.annulus_dirichletEnergy_le_endpointDensities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.annulus_dirichletEnergy_le_endpointDensities

/-- info: 'JainFirst.StripCompactness.annulus_dirichletEnergy_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.annulus_dirichletEnergy_le_exp_mul

/-- info: 'JainFirst.StripCompactness.annulus_dirichletEnergy_le_rpow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.annulus_dirichletEnergy_le_rpow_mul

/-- info: 'JainFirst.StripCompactness.halfAnnulus_dirichletEnergy_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.halfAnnulus_dirichletEnergy_le_exp_mul

/-- info: 'JainFirst.StripCompactness.halfAnnulus_dirichletEnergy_le_rpow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.halfAnnulus_dirichletEnergy_le_rpow_mul

/-- info: 'JainFirst.StripCompactness.exists_sourceDependent_annulus_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_sourceDependent_annulus_oscillation
