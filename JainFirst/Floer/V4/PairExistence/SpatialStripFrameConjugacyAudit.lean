module

public import JainFirst.Analysis.SpatialHamiltonianResidualDifferential
public import JainFirst.Analysis.FrameLinearization
public import JainFirst.Floer.V4.PairExistence.SpatialStripFrameConjugacy

/-! Public checks for the exact Hamiltonian derivative and completed transport. -/

/--
info: 'JainFirst.Analysis.fderiv_spatialChartHamiltonianResidual_in_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Analysis.fderiv_spatialChartHamiltonianResidual_in_frame

/-- info: 'JainFirst.Analysis.framedFirstJet_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Analysis.framedFirstJet_change

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap
