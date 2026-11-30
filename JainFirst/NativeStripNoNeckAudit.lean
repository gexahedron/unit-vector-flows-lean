module

public import JainFirst.HamiltonianStripNoNeck
public import JainFirst.NativeStripBoundedCutEnergy
public import JainFirst.NativeStripGlobalConfinement

/-! # Public checks for the actual total no-neck energy -/

/-- info: 'JainFirst.StripCompactness.exists_norm_mvfderiv_chart_le_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_norm_mvfderiv_chart_le_ambient

/-- info: 'JainFirst.Floer.exists_nativeStrip_chart_gradientBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_nativeStrip_chart_gradientBound

/-- info: 'JainFirst.Floer.nativeStrip_locallySmallNeck_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.nativeStrip_locallySmallNeck_controls

/-- info: 'JainFirst.StripCompactness.abs_sliceAction_le_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.abs_sliceAction_le_product

/-- info: 'JainFirst.StripCompactness.abs_neckAreaWithin_le_cut_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.abs_neckAreaWithin_le_cut_product

/-- info: 'JainFirst.Floer.V4.abs_hamiltonianStrip_neck_mass_le_cut_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.abs_hamiltonianStrip_neck_mass_le_cut_product

/-- info: 'JainFirst.Floer.V4.tendsto_hamiltonianStrip_neck_energy_zero_of_cut_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.tendsto_hamiltonianStrip_neck_energy_zero_of_cut_product

/-- info: 'JainFirst.Floer.V4.tendsto_hamiltonianStrip_neck_energy_zero_of_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.tendsto_hamiltonianStrip_neck_energy_zero_of_local_mass

/-- info: 'JainFirst.Floer.V4.hamiltonianStrip_energy_eq_zero_of_bounded_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hamiltonianStrip_energy_eq_zero_of_bounded_cut

/-- info: 'JainFirst.Floer.whole_strip_tendsto_of_slice_width_atOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.whole_strip_tendsto_of_slice_width_atOutput
