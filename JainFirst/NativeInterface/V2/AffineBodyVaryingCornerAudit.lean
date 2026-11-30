module

public import JainFirst.NativeInterface.V2.AffineBodyCornerConformalLimit

/-!
# Affine moving-body corner verification

The guards cover joint numerical regularity, ordered marking, both node
limits, and the full actual conformal corner certificate.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contDiff_movingInputGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contDiff_movingInputGap

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contDiffAt_movingEdgeDilation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contDiffAt_movingEdgeDilation

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contDiffAt_movingPathCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contDiffAt_movingPathCoefficients

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.bodyDomains_outputFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.bodyDomains_outputFrame

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBody_gap_width_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBody_gap_width_tendsto

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBody_edgeDilation_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBody_edgeDilation_tendsto

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBody_edgeDilation_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBody_edgeDilation_ratio_tendsto

/--
info: 'JainFirst.NativeInterface.V2.BoundaryAffine.between_trans_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.BoundaryAffine.between_trans_ratio

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyEdgeChange_tendstoUniformly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyEdgeChange_tendstoUniformly

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBody_relativeGauge_fibre_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBody_relativeGauge_fibre_uniform

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_retainedNodeLimits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_retainedNodeLimits

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyExternalIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyExternalIndex_eq

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.withDomains_coordinate_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.withDomains_coordinate_tendsto

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.withDomains_dilation_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.withDomains_dilation_tendsto

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerGauge_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerGauge_real

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerPulledCoordinate_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerPulledCoordinate_puncture

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerGauge_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCornerGauge_output

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_puncture_commonLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_puncture_commonLimit

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_conformalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyCorner_conformalLimit

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyTrackedCornerLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyTrackedCornerLimit
