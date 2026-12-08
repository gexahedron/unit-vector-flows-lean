module

public import JainFirst.Unconditional.FaceBuildingInjectivity.Main
/-! # Axiom checks for the lane `face_building_injectivity`

Blueprint action `face-list--face-building-injectivity`. Every public declaration of the modules of
`JainFirst.Unconditional.FaceBuildingInjectivity` depends at most on `propext`, `Classical.choice` and
`Quot.sound` (`sideIndex_injective` on `propext` only). Private and compiler-generated declarations are covered by the exhaustive scan `AuditScan`. -/

/-! ### `JainFirst.Unconditional.FaceBuildingInjectivity.DiscAut` -/

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.closedDiscImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.closedDiscImage

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.interior_closedDiscImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.interior_closedDiscImage

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.sphere_coe_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.sphere_coe_closedDisc

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.symm_image_closedDiscImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.symm_image_closedDiscImage

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.image_interior_closedDiscImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.image_interior_closedDiscImage

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_mem_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_mem_openDisc

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_mem_discBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_mem_discBoundary

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_symm_affineRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_symm_affineRead

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_affineRead_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.affineRead_affineRead_symm

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.differentiableAt_affineRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.differentiableAt_affineRead

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.sphere_ne_infty_of_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.sphere_ne_infty_of_closedDisc

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.sphereDiscAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.sphereDiscAut

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.sphereDiscAut_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.sphereDiscAut_toFun

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.coe_sphereDiscAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.coe_sphereDiscAut

/-! ### `JainFirst.Unconditional.FaceBuildingInjectivity.Components` -/

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.closedDisc_eq_surface_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.closedDisc_eq_surface_union

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.image_closedDiscImage_of_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.image_closedDiscImage_of_surface

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.moduliPoint_eq_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.moduliPoint_eq_of_sphere

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.fibre_eq_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.fibre_eq_of_sphere

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.gl_smul_of_fix_zero_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.gl_smul_of_fix_zero_infty

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.side_eq_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.side_eq_of_sphere

/-! ### `JainFirst.Unconditional.FaceBuildingInjectivity.Faces` -/

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.reparamData_edges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.reparamData_edges_eq

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.mk_ne_of_edges_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.mk_ne_of_edges_ne

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.positiveParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.positiveParam

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.positiveFaceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.positiveFaceBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.discParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.discParam

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.sideIndex_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.sideIndex_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.faceBuildingAt_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.faceBuildingAt_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.faceData_mk_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.faceData_mk_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.discFaceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.discFaceBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.positiveFaceBuilding_ne_discFaceBuilding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.positiveFaceBuilding_ne_discFaceBuilding

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.interiorBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.interiorBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.interiorBuilding_ne_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.interiorBuilding_ne_face

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.assembled_toFull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.assembled_toFull_injective

/-! ### `JainFirst.Unconditional.FaceBuildingInjectivity.UnaryFaces` -/

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceOf

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceOf_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.unaryFaceBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.rigidOfIsolated_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.rigidOfIsolated_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.isolatedFaceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.isolatedFaceBuilding_injective

/-! ### `JainFirst.Unconditional.FaceBuildingInjectivity.Main` -/

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.stage_faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.stage_faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.base_faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.base_faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.stage_unary_faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.stage_unary_faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.stage_carrier_faceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.stage_carrier_faceBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.stage_toFull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.stage_toFull_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.base_toFull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.base_toFull_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.trine_faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.trine_faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.trine_unary_faceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.trine_unary_faceMap_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.trine_carrier_faceBuilding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.trine_carrier_faceBuilding_injective

/-- info: 'JainFirst.Unconditional.FaceBuildingInjectivity.trine_toFull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FaceBuildingInjectivity.trine_toFull_injective
