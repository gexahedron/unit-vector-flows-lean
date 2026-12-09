module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformFirstJet

/-! Axiom guards for the noncompact local mean-value and actual closed-strip gradient bound. -/

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_localHalfMeanValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cobordismFixedBoundary_localHalfMeanValue

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_stripMeanValue_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_stripMeanValue_readback

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_uniformAmbientFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cobordismFixedBoundary_uniformAmbientFirstJet
