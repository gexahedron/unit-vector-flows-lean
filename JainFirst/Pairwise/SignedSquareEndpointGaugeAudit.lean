module

public import JainFirst.Pairwise.SignedSquareEndpointGauge

/-! Axiom audit for the full-chord endpoint gauge. -/

/-- info: 'JainFirst.Pairwise.exists_endpoint_gauge_of_agree_on_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Pairwise.exists_endpoint_gauge_of_agree_on_closed

/-- info: 'JainFirst.Floer.signedSquareClass_boundary_eq_endChain_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.signedSquareClass_boundary_eq_endChain_sub

/-- info: 'JainFirst.Floer.exists_signedSquare_endpoint_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.exists_signedSquare_endpoint_gauge
