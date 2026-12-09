module

public import JainFirst.Unconditional.Polygon.Caps.Excision.PolygonPlaneFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Unconditional.Polygon.Caps.Excision.RowDecomposition
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficient
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficientNeck
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficientBound

/-!
# Axiom audit for the glued loop and glued operator of node `linear-excision`

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) and (12.3); McDuff–Salamon,
*J-holomorphic curves*, Theorem C.1.10. Every exported declaration of the modules owned by agent
`excision-loop` depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.radialRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.radialRetraction

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.radialRetraction_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.radialRetraction_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.norm_radialRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.norm_radialRetraction

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_radialRetraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_radialRetraction

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.hasLocalSmoothBases_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.hasLocalSmoothBases_of_sphere

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_of_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_of_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_complexPi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_complexPi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.imagUnit_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.imagUnit_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_of_isMaximalTotallyReal_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_of_isMaximalTotallyReal_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_local_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_local_independent

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_open_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_open_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isClosed_endHalfStrip'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isClosed_endHalfStrip'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_nhds_puncture_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_nhds_puncture_depth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonPlanes_localBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonPlanes_localBasis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_endPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_endPlanes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_lowerPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_lowerPlane

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_upperPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_upperPlane

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capFrame_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capFrame_basis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrameInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrameInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapStart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlanes_eq_map

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_excisionCapStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_excisionCapStart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFrame_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlane_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapPlane_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCap_localBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCap_localBasis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.iSup_polygonPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.iSup_polygonPlanes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_map_endC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_map_endC

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_agree

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapActive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapActive

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapActive_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapActive_unique

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_of_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_of_active

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_of_inactive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_of_inactive

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circle_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circle_mem_closedDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circle_mem_discBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circle_mem_discBoundary

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_polygon

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_cap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_hasLocalSmoothBases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPlanes_hasLocalSmoothBases

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circlePlanes_excisionLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circlePlanes_excisionLoop

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_smooth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_polygon

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_cap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_outputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_outputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_inputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionLoop_inputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowB

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowC

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowB_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowB_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowC_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_decomp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_eq_replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_eq_replacement

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_mem_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_mem_openStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_deep_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRow_deep_at

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.first_ne_zero_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.first_ne_zero_of_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weight_pos_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weight_pos_of_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedSecond_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedSecond_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedFirst_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedFirst_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedWeight_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_inv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGaugeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGaugeInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.imagCLM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.imagCLM

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.imagCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.imagCLM_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_inverse

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_apply_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionRowCInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionRowCInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_apply_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInvInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInvInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv_invertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_apply_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowCInv_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapDomain_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapData_second

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_subset_excisionCapSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_subset_excisionCapSurface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoeffFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoeffFormula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_polygon_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_polygon_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_cap_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_cap_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetScalar_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetScalar_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTargetScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTargetScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTarget_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTargetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionTargetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapScalar_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapScalar_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTarget_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapTargetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapTargetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetInv_excisionTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetInv_excisionTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoeffFormula_eq_zero_of_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoeffFormula_eq_zero_of_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_stripFibreJetField_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_stripFibreJetField_of_isOpen

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.norm_stripFibreJetField_inl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.norm_stripFibreJetField_inl_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA_deep_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionRowA_deep_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_endDeepOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_endDeepOpen

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_endDepth_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_endDepth_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionRowA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionRowA

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionCoeffFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionCoeffFormula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endSym_zeroth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endSym_zeroth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.norm_excisionRowA_collar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.norm_excisionRowA_collar_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTruncated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTruncated

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_excisionTruncated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_excisionTruncated

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_compact_excisionTruncated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_compact_excisionTruncated

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_excisionCoeffFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_excisionCoeffFormula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_excisionCoefficientFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_excisionCoefficientFun

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficient_support

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_eq_zero_of_not_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_eq_zero_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_eq_zero_of_cap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_truncated_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_truncated_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_capCore_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_capCore_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.two_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.two_lt_four

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOperator

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOperator_isFredholm_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOperator_isFredholm_index
