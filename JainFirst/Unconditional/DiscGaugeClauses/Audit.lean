module

public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit

/-! # Axiom checks for the lane `disc_gauge_clauses`

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`. Every public declaration
registered by the modules `Interfaces`, `Collapse`, `Main` and `ConsumerFit` of
`JainFirst.Unconditional.DiscGaugeClauses` depends at most on `propext`, `Classical.choice` and `Quot.sound`.
Compiler-generated auxiliary declarations (`_proof_`, `match_`, `eq_` and `_simp_` lemmas), which the
auxiliary-declaration linter rejects as `#print axioms` targets, are not listed; the declarations using them
are. Private declarations are not listed either; the exhaustive scan in `AuditScan` covers every constant of
these modules. -/

/-! ### `JainFirst.Unconditional.DiscGaugeClauses.Interfaces` -/

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.GaugeClauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.GaugeClauses

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.discBuildingGauges_zero

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.parametrizedConverges_iff_gaugeClauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.parametrizedConverges_iff_gaugeClauses

/-! ### `JainFirst.Unconditional.DiscGaugeClauses.Collapse` -/

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGL_inv_mul_levelGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGL_inv_mul_levelGL

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGauge_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGauge_neg_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGauge_symm_levelGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.boundaryWindowGauge_symm_levelGauge

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_boundaryWindowGauge_symm_levelGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_boundaryWindowGauge_symm_levelGauge

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_boundaryWindowGauge_symm_levelGauge_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_boundaryWindowGauge_symm_levelGauge_chart

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_levelGauge_symm_boundaryWindowGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_levelGauge_symm_boundaryWindowGauge

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_levelGauge_symm_boundaryWindowGauge_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_levelGauge_symm_boundaryWindowGauge_chart

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_windowCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_windowCore

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.collapses_windowCoreInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.collapses_windowCoreInv

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.levelGL_inv_mul_boundaryWindowGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.levelGL_inv_mul_boundaryWindowGL

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.levelGauge_symm_boundaryWindowGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.levelGauge_symm_boundaryWindowGauge

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.mem_closedStrip_boundaryTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.mem_closedStrip_boundaryTime

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_inv_smul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_inv_smul_coe

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_inv_smul_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_inv_smul_infty

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_smul_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.rescaleGL_smul_infty

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.stripExp_boundaryTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.stripExp_boundaryTime

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.tendsto_windowCentre_sub_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.tendsto_windowCentre_sub_iff

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.unaryStripCoordinate_windowCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.unaryStripCoordinate_windowCentre

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.windowCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.windowCentre

/-! ### `JainFirst.Unconditional.DiscGaugeClauses.Main` -/

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_zero

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.discToUpper_im_of_mem_discBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.discToUpper_im_of_mem_discBoundary

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.eventually_boundaryWindow_mem_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.eventually_boundaryWindow_mem_side

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.eventually_boundaryWindow_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.eventually_boundaryWindow_regular

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.eventually_windowSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.eventually_windowSmall

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.exists_margin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.exists_margin_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.exists_side_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.exists_side_of_valid

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding_of_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding_of_centres

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding_of_mem_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_discBuilding_of_mem_side

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_unaryDiscBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.gaugeClauses_unaryDiscBuilding

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.mem_side_of_unaryTime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.mem_side_of_unaryTime_eq

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.parent_eq_zero_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.parent_eq_zero_of_valid

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.sideLabels_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.sideLabels_of_valid

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_zero

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.unaryDiscBuilding_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.unaryDiscBuilding_label

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.unaryTime_chart_boundaryTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.unaryTime_chart_boundaryTime

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.unaryTime_mem_boundaryTimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.unaryTime_mem_boundaryTimes

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.windowTime_of_mem_discBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.windowTime_of_mem_discBoundary

/-! ### `JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit` -/

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_disc

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.buildingLocus_discBuilding_root

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.discBuilding_equationConverges_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.discBuilding_equationConverges_disc

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.nodeFlags_discBuilding_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.nodeFlags_discBuilding_one

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.nodeFlags_discBuilding_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.nodeFlags_discBuilding_zero

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.one_mem_nodeFlags_discBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.one_mem_nodeFlags_discBuilding

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.parametrizedConverges_discBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.parametrizedConverges_discBuilding

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_disc

/-- info: 'JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscGaugeClauses.smoothBuildingLocus_discBuilding_root
