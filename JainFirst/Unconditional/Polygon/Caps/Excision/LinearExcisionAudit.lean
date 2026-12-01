module

public import JainFirst.Unconditional.Polygon.Caps.Excision.MixedCross
public import JainFirst.Unconditional.Polygon.Caps.Excision.MixedCrossStrip
public import JainFirst.Unconditional.Polygon.Caps.Excision.AssemblyOne
public import JainFirst.Unconditional.Polygon.Caps.Excision.Assembly
public import JainFirst.Unconditional.Polygon.Caps.Excision.AssemblyIndex

/-!
# Axiom audit for the assembly of node `linear-excision`

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9), all ends at once as in (12.3),
proved by excision. Every exported declaration of the modules owned by agent `excision-assembly`
(`MixedCross`, `MixedCrossStrip`, `AssemblyOne`, `Assembly`, `AssemblyIndex`) depends at most on `propext`, `Classical.choice`,
`Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_T_Ti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_T_Ti

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_stripFibreJetField_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_stripFibreJetField_fst

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_capCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_capCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyCutoff_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyCutoff_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_neck_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_neck_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃_lhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃_lhs

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_add_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_add_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_sum_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_sum_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_discA₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_valueL_discA₂₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃_rhs

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y_lhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y_lhs

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discA₂₃Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discA₂₃Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y_rhs

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_stripFibreJetField_discBackwardJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_stripFibreJetField_discBackwardJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_eq_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_discBackwardJet_eq_of_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_jetSign_discBackwardJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_jetSign_discBackwardJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedNeckField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedNeckField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_surface_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_surface_mem_nhds

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_excisionGaugeInv_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_excisionGaugeInv_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_eventually_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_eventually_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyComposite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyComposite

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyJet_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_polyJet_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_capJet_shallow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_capJet_shallow

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_inputCapJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_outputCapJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_signed_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_signed_false

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_signed_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_signed_true

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_input_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_input_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_output_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_output_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixed_T_targetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixed_T_targetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_input_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_input_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_output_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_output_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mixedCross₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_stripFibreJetField_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_stripFibreJetField_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_tsupport_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_tsupport_sin_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_cos_sq_frame_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_cos_sq_frame_eventually

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_jetLift_eq_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_jetLift_eq_of_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_jetLift_neg_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_jetLift_neg_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_mem_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_mem_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₁_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₁_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₁Y_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₁Y_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₂In_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₂In_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₂Out_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.assembly_one₂Out_point

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionOne₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₂₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₂₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_a₂₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₃₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₃₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₄₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₄₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₃₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₃₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₄₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSourceMaps_b₄₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₂₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₂₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_a₂₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₃₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₃₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₄₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₄₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₃₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₃₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₄₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetMaps_b₄₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₂₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₂₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCommutator₂₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_index_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_index_centre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_index_maslov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_index_maslov
