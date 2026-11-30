module

public import JainFirst.StripFiniteEnergySliceAction
public import JainFirst.Floer.V4.PairExistence.ConfinedHamiltonianStrip
public import JainFirst.Floer.V4.PairExistence.StationaryStripIsolation
public import JainFirst.Floer.V4.PairExistence.RoundGraphStationaryIsolation

/-! Axiom checks for the compact-open isolation used in the actual product comparison. -/

/-- info: 'JainFirst.StripCompactness.integrable_stripSlice_speedSq_of_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.integrable_stripSlice_speedSq_of_window_bound

/-- info: 'JainFirst.StripCompactness.integral_stripAreaDensity_eq_zero_of_finite_chart_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.integral_stripAreaDensity_eq_zero_of_finite_chart_jet

/-- info: 'JainFirst.Floer.V4.chordFlowStrip_energy_eq_zero_of_compactDarboux_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStrip_energy_eq_zero_of_compactDarboux_image

/-- info: 'JainFirst.Floer.V4.exists_chordStationaryStrip_native_map_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_chordStationaryStrip_native_map_ball

/-- info: 'JainFirst.Floer.V4.isOpen_singleton_chordStationaryStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.isOpen_singleton_chordStationaryStrip

/-- info: 'JainFirst.Floer.V4.roundGraphRelative_isOpen_singleton_chordStationaryStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphRelative_isOpen_singleton_chordStationaryStrip
