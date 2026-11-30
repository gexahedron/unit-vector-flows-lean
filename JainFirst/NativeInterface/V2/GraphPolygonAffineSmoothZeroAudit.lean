module

public import JainFirst.NativeInterface.V2.GraphPolygonAffineSmoothZero
public import JainFirst.NativeInterface.PolygonValueTubeTransportResidual

/-! Public-import axiom checks for the literal affine weighted section,
its moved tube and the recovered pointwise physical polygon equation. -/

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedFrame_apply_of_tube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedFrame_apply_of_tube_eq

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedMap_smoothValue_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedMap_smoothValue_eqOn

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedWeightedNativeResidual_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedWeightedNativeResidual_ae

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.transportedWeightedResidual_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.transportedWeightedResidual_ae

/-- info: 'JainFirst.NativeInterface.perturbedCR_of_weightedResidual_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.perturbedCR_of_weightedResidual_ae_zero

/-- info: 'JainFirst.NativeInterface.continuousOn_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.continuousOn_weightedJet

/-- info: 'JainFirst.NativeInterface.continuousOn_polygonAffineSmoothRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.continuousOn_polygonAffineSmoothRaw

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonAffineWeightedResidual_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonAffineWeightedResidual_eq_native

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonAffineSmoothZero_perturbedCR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonAffineSmoothZero_perturbedCR
