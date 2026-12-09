module

import JainFirst.Pairwise.TrineSpatialResidualPotentialEnd
import JainFirst.Pairwise.TrineSpatialResidualCompactCenter
import JainFirst.Pairwise.TrineSpatialSectionCoefficientConvergence
import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
import JainFirst.Pairwise.TrineSpatialSectionEndNormalizedGauge
import JainFirst.Pairwise.TrineSpatialSectionHeightGauge
import JainFirst.Pairwise.TrineSpatialSectionPlateauBounds

/-! Axiom audit for the literal height strip frame, end, and weighted derivative constructions. -/


/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualPotential_at_constantEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualPotential_at_constantEnd

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualRead_at_compactCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualRead_at_compactCenter

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialResidualLinearCoefficients_exp_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialResidualLinearCoefficients_exp_limit

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTangentAt_exists_boundaryAxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTangentAt_exists_boundaryAxes

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_smoothCompactUnitaryPathPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_smoothCompactUnitaryPathPlateau

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_endNormalizedRoundGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_endNormalizedRoundGauge

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_chordFlow_inverse_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_chordFlow_inverse_deriv

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiff_trineSpatial_chordFlow_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiff_trineSpatial_chordFlow_inverse

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialInverseFlowEquiv_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialInverseFlowEquiv_complex

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialInverseFlowEquiv_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialInverseFlowEquiv_area

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialRoundPointCoordinates_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialRoundPointCoordinates_area

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightNormalizedGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightNormalizedGauge

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_plateau_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_plateau_memLp
