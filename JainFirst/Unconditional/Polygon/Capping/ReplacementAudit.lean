module

public import JainFirst.Unconditional.Polygon.Capping.ComplexStructurePath
public import JainFirst.Unconditional.Polygon.Capping.DeepReplacement
public import JainFirst.Unconditional.Polygon.Capping.EndNativeModelDecay
public import JainFirst.Unconditional.Polygon.Capping.EndFrameModels
public import JainFirst.Unconditional.Polygon.Capping.CentreReplacement
public import JainFirst.Unconditional.Polygon.Capping.OrientedFrameParity
public import JainFirst.Unconditional.Polygon.Capping.TameGauge

/-!
# Axiom audit for Lemma 2 of C3 (deep replacement) and the Lemma 5 core (gate2-capping2)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Capping.complexPath_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.complexPath_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Capping.complexPath_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.complexPath_zero

/--
info: 'JainFirst.Unconditional.Polygon.Capping.complexPath_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.complexPath_one

/--
info: 'JainFirst.Unconditional.Polygon.Capping.complexPath_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.complexPath_sub

/--
info: 'JainFirst.Unconditional.Polygon.Capping.isUnit_complexPathFrame_and_norm_inverse_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.isUnit_complexPathFrame_and_norm_inverse_le

/--
info: 'JainFirst.Unconditional.Polygon.Capping.norm_complexPath_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.norm_complexPath_sub_le

/--
info: 'JainFirst.Unconditional.Polygon.Capping.contDiffOn_complexPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.contDiffOn_complexPath

/--
info: 'JainFirst.Unconditional.Polygon.Capping.eq_stripCRJetCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.eq_stripCRJetCoefficient

/--
info: 'JainFirst.Unconditional.Polygon.Capping.replaceJet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.replaceJet_zero

/--
info: 'JainFirst.Unconditional.Polygon.Capping.replaceJet_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.replaceJet_one

/--
info: 'JainFirst.Unconditional.Polygon.Capping.norm_replaceJet_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.norm_replaceJet_sub_le

/--
info: 'JainFirst.Unconditional.Polygon.Capping.jetPrincipal_replaceJet_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.jetPrincipal_replaceJet_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Capping.contDiffOn_replaceJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.contDiffOn_replaceJet

/--
info: 'JainFirst.Unconditional.Polygon.Capping.EndFrameModel.toEndFrameData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.EndFrameModel.toEndFrameData

/--
info: 'JainFirst.Unconditional.Polygon.Capping.EndFrameModel.exists_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.EndFrameModel.exists_correction

/--
info: 'JainFirst.Unconditional.Polygon.Capping.EndFrameModel.exists_replacementField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.EndFrameModel.exists_replacementField

/--
info: 'JainFirst.Unconditional.Polygon.Capping.ae_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.ae_sum_apply

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_deepReplacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_deepReplacement

/--
info: 'JainFirst.Unconditional.Polygon.Capping.contDiffOn_stripEndChartJetSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.contDiffOn_stripEndChartJetSymbol

/--
info: 'JainFirst.Unconditional.Polygon.Capping.jetPrincipal_stripEndChartJetSymbol_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.jetPrincipal_stripEndChartJetSymbol_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_roundGraphPolygonEnd_nativeModel_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_roundGraphPolygonEnd_nativeModel_decay

/--
info: 'JainFirst.Unconditional.Polygon.Capping.selectedEnd_endFrameModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.selectedEnd_endFrameModel

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_endFrameModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_endFrameModels

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_centreDeepReplacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_centreDeepReplacement

/--
info: 'JainFirst.Unconditional.Polygon.Capping.maslovIndex_even_of_real_positive_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.maslovIndex_even_of_real_positive_return

/--
info: 'JainFirst.Unconditional.Polygon.Capping.maslovIndex_mod_two_eq_zero_of_real_positive_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.maslovIndex_mod_two_eq_zero_of_real_positive_return

/--
info: 'JainFirst.Unconditional.Polygon.Capping.isUnit_complexPathFrame_of_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.isUnit_complexPathFrame_of_tame

/--
info: 'JainFirst.Unconditional.Polygon.Capping.tame_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.tame_gauge

/--
info: 'JainFirst.Unconditional.Polygon.Capping.complexPath_mul_self_of_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.complexPath_mul_self_of_tame
