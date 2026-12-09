module

public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior
public import JainFirst.Unconditional.Extraction.SmallEnergy.Normalization
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedBoundary
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryDensity
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedStripComplex
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedComponentComplex

/-! # Axiom checks for the local estimates and their application to the selected family -/

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_floer_meanValue_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_floer_meanValue_of_tendstoContDiffAt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_floerEnergyDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_floerEnergyDensity_le

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_norm_fderiv_comp_sq_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_norm_fderiv_comp_sq_le_chart

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderiv_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderiv_comp_le

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_interior

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_interior

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.perturbedDensity_eq_floerEnergyDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.perturbedDensity_eq_floerEnergyDensity

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.isComplexLinearMap_toReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.isComplexLinearMap_toReal_iff

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.oneFormCorrected_boundary_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.oneFormCorrected_boundary_orthogonal

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_eventually_bound_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_eventually_bound_iteratedFDeriv

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.tendstoContDiffAt_pushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.tendstoContDiffAt_pushforward

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_correctedGraph_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_correctedGraph_window

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_boundary_meanValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_boundary_meanValue

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_boundary_meanValue_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_boundary_meanValue_transport

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_adaptedTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_adaptedTransition

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.chartEquation_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.chartEquation_within

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_chart_boundary_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_local_chart_boundary_estimate

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_floerEnergyDensity_le_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_floerEnergyDensity_le_rep

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.setIntegral_halfDisc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.setIntegral_halfDisc_le

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_norm_fderivWithin_comp_sq_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_norm_fderivWithin_comp_sq_le_chart

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.hofer_upperHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.hofer_upperHalf

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.sq_mul_sq_le_of_hofer_upperHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.sq_mul_sq_le_of_hofer_upperHalf

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_interior_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_interior_local_bound

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_boundary_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_boundary_local_bound

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_boundary_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_boundary_derivative

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_of_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_of_mem_nhds

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.continuousLinearMapAt_perturbedMFDerivWithin_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.continuousLinearMapAt_perturbedMFDerivWithin_apply

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_eq_inChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_eq_inChartAt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_floerEnergyDensityWithin_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_floerEnergyDensityWithin_le_chart

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_reflectExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_reflectExt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.tendstoContDiffAt_reflectExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.tendstoContDiffAt_reflectExt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.sum_smul_compContinuousLinearMap_heightScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.sum_smul_compContinuousLinearMap_heightScale

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.hasFTaylorSeriesUpToOn_reflectExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.hasFTaylorSeriesUpToOn_reflectExt

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.reflectMoments_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.reflectMoments_three

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.halfExt_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.halfExt_converges

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.halfChartDataConverge_reflectDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.halfChartDataConverge_reflectDomain

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_interior_local_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_interior_local_density_bound

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_boundary_local_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_boundary_local_density_bound

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_boundary

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_boundary_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_boundary_oneSided

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_boundary

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_almostComplexInChartAt_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_almostComplexInChartAt_family

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.halfChartDataConvergeWithin_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.halfChartDataConvergeWithin_const

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.stripLower_halfChartDataConvergeWithin_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.stripLower_halfChartDataConvergeWithin_const

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.stripUpper_halfChartDataConvergeWithin_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.stripUpper_halfChartDataConvergeWithin_const

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.floerEnergyDensityWithin_comp_affine

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.fderivWithin_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.fderivWithin_comp_affine

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.strip_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.strip_reading

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_smallEnergy_strip

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_smallEnergy_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_smallEnergy_strip

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_strip_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selected_smallEnergy_strip_complex

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_interior

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_boundary

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.exists_polygonBoundary_componentWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.exists_polygonBoundary_componentWindow

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_interior_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_interior_complex

/-- info: 'JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_boundary_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Extraction.SmallEnergy.selectedComponent_smallEnergy_boundary_complex
