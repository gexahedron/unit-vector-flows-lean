module

public import JainFirst.Unconditional.Polygon.Caps.ExcisionAlgebra
public import JainFirst.Unconditional.Polygon.Caps.CapDomain
public import JainFirst.Unconditional.Polygon.Caps.CapSobolev
public import JainFirst.Unconditional.Polygon.Caps.InputCapData
public import JainFirst.Unconditional.Polygon.Caps.CapPath
public import JainFirst.Unconditional.Polygon.Caps.InputCapPlanes
public import JainFirst.Unconditional.Polygon.Caps.OutputCapData
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
public import JainFirst.Unconditional.Polygon.Caps.SelectedCaps
public import JainFirst.Unconditional.Polygon.Caps.CapSpaces
public import JainFirst.Unconditional.Polygon.Caps.CapOrientation
public import JainFirst.Unconditional.Polygon.Caps.SelectedCapFredholm
public import JainFirst.Unconditional.Polygon.Caps.CapNeckInstances
public import JainFirst.Unconditional.Polygon.Caps.SelectedCapNeck

/-!
# Axiom audit for the gate2-caps package (Seidel §11–12 caps, gluing (11.9) by excision)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.index_add_of_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.index_add_of_excision

/--
info: 'JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.equiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.reflectEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.reflectEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.inputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.inputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.outputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.outputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capSobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capSobolevData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capSobolevData_on_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capSobolevData_on_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.strip_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.strip_fderiv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_cylindrical

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_eq_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_eq_polygon

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapPath.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapPath.nonempty

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapPath.exists_map_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapPath.exists_map_orientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapPath.exists_map_basis_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapPath.exists_map_basis_orientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapPath.flip_endMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapPath.flip_endMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_isLagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapFrame_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapFrame_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapFrameInv_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapFrameInv_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_strip_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_strip_model

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapPlanes_trace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapCoord_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapCoord_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapFactor_mul_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapFactor_mul_coord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_cylindrical

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_eq_polygon_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapSobolevData_eq_polygon_reflect

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_isLagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapFrame_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapFrame_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapFrameInv_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapFrameInv_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_strip_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_strip_model

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_trace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_wrongConvention' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapPlanes_wrongConvention

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedEndModel_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedEndModel_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCap_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCap_trace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapPath_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapPath_exists

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapPath_exists_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapPath_exists_basis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_trace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapPath_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapPath_exists

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapPath_exists_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapPath_exists_basis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.surface_eventuallyEq_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.surface_eventuallyEq_closedDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapW_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapW_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapW_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapW_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCap_neck_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCap_neck_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCap_neck_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCap_neck_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSpace_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSpace_data

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapSpace_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapSpace_data

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCap_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCap_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCap_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCap_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCap_neck_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCap_neck_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_neck_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_neck_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCap_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCap_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.range_braneLowerDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.range_braneLowerDiff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.range_braneUpperDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.range_braneUpperDiff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.braneLowerTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.braneLowerTransport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.braneUpperTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.braneUpperTransport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.chartFrame_comp_lowerFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chartFrame_comp_lowerFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.chartFrame_comp_upperFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chartFrame_comp_upperFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_inputCapPath_braneOrientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_inputCapPath_braneOrientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_outputCapPath_braneOrientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_outputCapPath_braneOrientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_inputCapPath_not_braneOrientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_inputCapPath_not_braneOrientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedStripDataAtEnd_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedStripDataAtEnd_hamiltonian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedEndChord_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedEndChord_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCap_braneOrientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCap_braneOrientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_braneOrientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCap_braneOrientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.writeEndW1pInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.writeEndW1pInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capEndMaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capEndMaps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capEndModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capEndModel

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capOperator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capOperator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capOperator_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capOperator_weightedJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capOperator_isFredholm_of_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capOperator_isFredholm_of_row

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capRowOperator_nativeBodyRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capRowOperator_nativeBodyRow

/--
info: 'JainFirst.Unconditional.Polygon.Caps.polygonW1p_le_of_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.polygonW1p_le_of_refinement

/--
info: 'JainFirst.Unconditional.Polygon.Caps.cutoffTransfer_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.cutoffTransfer_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capBoundaryParametrixMaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capBoundaryParametrixMaps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capInteriorParametrixMaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capInteriorParametrixMaps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capBodyLocalModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capBodyLocalModels

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capRowOperator_isFredholm_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capRowOperator_isFredholm_of_data

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capOperator_isFredholm_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capOperator_isFredholm_of_data

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_capRefinementData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_capRefinementData

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapDisplacement.endInverse_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapDisplacement.endInverse_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapOperator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapOperator_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapOperator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapOperator_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.isInvertible_stripConstantPrincipal_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.isInvertible_stripConstantPrincipal_reflect

/--
info: 'JainFirst.Unconditional.Polygon.Caps.isInvertible_swapModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.isInvertible_swapModel

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_weightedJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_weightedJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapOperator_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapOperator_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.neckTransferL_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.neckTransferL_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.norm_neckTransferL_of_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.norm_neckTransferL_of_ae_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.neckJetMap_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.neckJetMap_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.measure_restrict_eq_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.measure_restrict_eq_of_density

/--
info: 'JainFirst.Unconditional.Polygon.Caps.weightedJet_frameTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.weightedJet_frameTransport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.fderiv_chartCoordinate_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.fderiv_chartCoordinate_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolygon

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyX_toCapX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyX_toCapX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapX_toPolyX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapX_toPolyX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyY_toCapY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPolyY_toCapY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapY_toPolyY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCapY_toPolyY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.exists_compact_neckValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.exists_compact_neckValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap_commutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap_commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toCap_commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPoly_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPoly_commutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.CapNeck.toPoly_commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.CapNeck.toPoly_commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapNeck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.outputCapNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.outputCapNeck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capSymbol_jetSign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capSymbol_jetSign

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedDeep_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedDeep_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedDeep_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedDeep_collar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedReplacementRow_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedReplacementRow_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedDeep_collar_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedDeep_collar_margin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedDeepSymbol_eq_capSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedDeepSymbol_eq_capSymbol

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedHarmonicSobolev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedHarmonicSobolev

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputCapNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputCapNeck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_norms

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutatorInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutatorInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutatorInv_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeck_commutatorInv_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_X_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckXInv_X_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_XInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckX_XInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv_Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckYInv_Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY_YInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedInputNeckY_YInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputCapNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputCapNeck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_coreField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_coreField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_norms

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutatorInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutatorInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutatorInv_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeck_commutatorInv_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_X_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckXInv_X_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_XInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckX_XInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv_Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckYInv_Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY_YInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.selectedOutputNeckY_YInv_ae
