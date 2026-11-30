module

public import JainFirst.GraphNativeStripConcentration
public import JainFirst.HomogeneousStripEdgeJets
public import JainFirst.HomogeneousStripLimitEquation
public import JainFirst.HomogeneousStripLimitMass

/-! # Public checks for native bounded-energy concentration -/

/-- info: 'JainFirst.Floer.V4.chordFlowStraightenedStrip_complexDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightenedStrip_complexDensity

/-- info: 'JainFirst.Floer.V4.chordFlowStraightenedStrip_complexMap_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightenedStrip_complexMap_recover

/-- info: 'JainFirst.Floer.V4.chordFlowStraightenedStrip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightenedStrip_energy

/-- info: 'JainFirst.Floer.V4.exists_graphNativeStrip_concentration_subseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_graphNativeStrip_concentration_subseq

/-- info: 'JainFirst.Floer.V4.exists_hamiltonianStrip_concentration_subseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_hamiltonianStrip_concentration_subseq

/-- info: 'JainFirst.Floer.higher_convergence_homogeneous_closed_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.higher_convergence_homogeneous_closed_edge

/-- info: 'JainFirst.Floer.higher_convergence_native_interior_timeDependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.higher_convergence_native_interior_timeDependent

/-- info: 'JainFirst.Floer.homogeneousStrip_limit_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.homogeneousStrip_limit_equation

/-- info: 'JainFirst.Floer.homogeneousStrip_limit_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.homogeneousStrip_limit_local_mass

/-- info: 'JainFirst.StripCompactness.exists_homogeneousStrip_concentration_subseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_homogeneousStrip_concentration_subseq

/-- info: 'JainFirst.StripCompactness.exists_native_concentration_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_native_concentration_cost

/-- info: 'JainFirst.StripCompactness.exists_sphere_of_native_infinite_boundary_distances_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_sphere_of_native_infinite_boundary_distances_local_mass

/-- info: 'JainFirst.StripCompactness.lintegral_rescaled_native_plane_le_of_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.lintegral_rescaled_native_plane_le_of_local_mass
