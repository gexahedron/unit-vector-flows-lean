module

public import JainFirst.BubbleAnnulusFamilyOscillation

/-! Guarded axiom audit for the actual converging-family annulus estimates. -/

/-- info: 'JainFirst.StripCompactness.exists_uniform_annulus_pointwise_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_annulus_pointwise_of_tendstoContDiffAt

/-- info: 'JainFirst.StripCompactness.exists_uniform_annulus_oscillation_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_annulus_oscillation_of_tendstoContDiffAt

/-- info: 'JainFirst.StripCompactness.exists_uniform_sourceDependent_annulus_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_sourceDependent_annulus_pointwise

/-- info: 'JainFirst.StripCompactness.exists_uniform_sourceDependent_annulus_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_sourceDependent_annulus_oscillation
