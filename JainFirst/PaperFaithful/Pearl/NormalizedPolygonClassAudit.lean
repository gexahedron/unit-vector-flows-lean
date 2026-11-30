module

public import JainFirst.Floer.NormalizedPolygonEndCharges
public import JainFirst.PaperFaithful.Pearl.NormalizedUnarySelfCaps

/-! Axiom audit of the explicit output reversal and canonical cap readback. -/

/-- info: 'JainFirst.Floer.outputReversalChain_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.outputReversalChain_boundary

/-- info: 'JainFirst.Floer.outputReversalClass_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.outputReversalClass_boundary

/-- info: 'JainFirst.Floer.outputReversalClass_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.outputReversalClass_map

/-- info: 'JainFirst.Floer.labelledChordEndChain_reverse_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.labelledChordEndChain_reverse_add

/-- info: 'JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_normalized_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_normalized_add

/-- info: 'JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_boundary

/-- info: 'JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_weight

/-- info: 'JainFirst.Floer.FilledPolygon.polygonClassWithLabels_boundary_orientedEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FilledPolygon.polygonClassWithLabels_boundary_orientedEnds

/-- info: 'JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_boundary_endCharges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FilledPolygon.normalizedPolygonClassWithLabels_boundary_endCharges

/-- info: 'JainFirst.NativeInterface.V2.disc_nativeSelfStripCappedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.disc_nativeSelfStripCappedClass

/-- info: 'JainFirst.NativeInterface.V2.disc_nativeSelfStripCappedClass_of_normalized_polygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.disc_nativeSelfStripCappedClass_of_normalized_polygon

/-- info: 'JainFirst.NativeInterface.V2.normalized_unarySelfPolygon_weight_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalized_unarySelfPolygon_weight_of_strip

/-- info: 'JainFirst.NativeInterface.V2.raw_unarySelfPolygon_weight_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.raw_unarySelfPolygon_weight_of_strip
