module

public import JainFirst.Pairwise.ClockedSquareCoefficientGauge

/-! Axiom audit for the time-cylinder comparison of labelled evaluations. -/

/-- info: 'JainFirst.Floer.clockedMap_relativeHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.clockedMap_relativeHomology

/-- info: 'JainFirst.Floer.clockedEvaluation_eq_of_boundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.clockedEvaluation_eq_of_boundary_eq_zero

/-- info: 'JainFirst.Floer.exists_clockedSquare_endpoint_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.exists_clockedSquare_endpoint_gauge
