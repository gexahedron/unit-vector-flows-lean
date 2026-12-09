module

import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import JainFirst.Floer.V4.PairExistence.RoundGraphNormalizedEndModel
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFeatureTail
import JainFirst.Floer.V4.PairExistence.SpatialTubeFlowComparison
import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import JainFirst.Floer.V4.PairExistence.SpatialStripSectionFredholm

/-!
# Axiom audit for the actual strip reference models and operator comparisons
-/

/--
info: 'JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning_form

/--
info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight

/--
info: 'JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning

/--
info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_variablePrincipal_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_variablePrincipal_at_weight

/--
info: 'JainFirst.Floer.V4.StripProductTransport.exists_certified_end_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.StripProductTransport.exists_certified_end_C1

/--
info: 'JainFirst.Floer.V4.StripProductTransport.exists_certified_end_C1_of_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.StripProductTransport.exists_certified_end_C1_of_chart

/--
info: 'JainFirst.Floer.V4.exists_roundGraphHeight_uniform_normalizedEndModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_roundGraphHeight_uniform_normalizedEndModels

/--
info: 'JainFirst.Floer.V4.exists_roundGraphSpatialFeature_fderivWithin_bound_of_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialFeature_fderivWithin_bound_of_chart

/--
info: 'JainFirst.Floer.V4.exists_roundGraphSpatialJetBackground_of_chart_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialJetBackground_of_chart_tails

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.tube_frame_forward_flow_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.tube_frame_forward_flow_symm

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.pairZerothResidualInFrame_eq_of_forward_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.pairZerothResidualInFrame_eq_of_forward_flow

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.undoHamiltonian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.undoHamiltonian

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.undoHamiltonian_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.undoHamiltonian_tube

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.forward_undoHamiltonian_tube_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.forward_undoHamiltonian_tube_eventually

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_isFredholm_of_variablePrincipal_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_isFredholm_of_variablePrincipal_at_weight
