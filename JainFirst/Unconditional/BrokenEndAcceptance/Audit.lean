module

public import JainFirst.Unconditional.BrokenEndAcceptance.Core
public import JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.BrokenEndAcceptance.Consumer
public import JainFirst.Unconditional.BrokenEndAcceptance.Selected
/-! # Axiom checks for the lane `broken_end_acceptance`

Blueprint action `strip-gluing--broken-end-acceptance`. Every public declaration of the modules of
`JainFirst.Unconditional.BrokenEndAcceptance` (structure fields and constructor included) depends at most on `propext`,
`Classical.choice` and `Quot.sound`. Private and compiler-generated declarations are covered by the exhaustive
scan `AuditScan`. -/

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.Core` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_subtypeMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_subtypeMk

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.fibreCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.fibreCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_fibreCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_fibreCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.oneDimensional_fibreCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.oneDimensional_fibreCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.polygonCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.polygonCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_polygonCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_polygonCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.polygonCurve_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.polygonCurve_val

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_moduliPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_moduliPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.positiveBrokenClass_eq_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.positiveBrokenClass_eq_of_face

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.strip_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.strip_eq_of_map_eq

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripPoint_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripPoint_eq_of_map_eq

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripModuliTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripModuliTransport

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripModuliTransport_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripModuliTransport_stripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.nonstationaryTransport_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.nonstationaryTransport_map

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stripPoint_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stripPoint_transport

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.polygonClass_transport_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.polygonClass_transport_add

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.unaryConfigurationStrip_ofStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.unaryConfigurationStrip_ofStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.homeomorph_moduliPoint_ofStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.homeomorph_moduliPoint_ofStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.symm_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.symm_stripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.homeomorph_apply_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.homeomorph_apply_mark

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_ofStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_ofStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_add

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_rigidOfIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_rigidOfIsolated

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_rigidTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_rigidTransport

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.positiveBrokenClass_isolatedFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.positiveBrokenClass_isolatedFace

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliCurve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliCurve_eq

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_moduliCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_moduliCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_moduliCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.moduliClass_moduliCurve

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.radius_pos

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.strip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.image

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.isOpen_image

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_strip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_moduliPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_moduliPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.chart_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.chart_transport

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.mk

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripPolygonCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripPolygonCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stripPolygonCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stripPolygonCurve

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripPolygonCurve_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripPolygonCurve_val

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_strip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_native

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_chart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.ofStrip_chart_apply

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.passage

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.unaryPolygonStripPoint_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.unaryPolygonStripPoint_chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.moduliClass_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.moduliClass_chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.moduliPoint_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.moduliPoint_native

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.native_map

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.isOpenEmbedding_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.isOpenEmbedding_chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.acceptancePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.acceptancePrefix

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.Stage` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_val

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_stripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stageCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_stageCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageCollarStrip_polygonClass

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_stageCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_stageCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_strip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_native_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_native_map

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_native

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_passage

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_unaryPolygonStripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_unaryPolygonStripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedFace

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageRetained_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageRetained_class

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stage_quotientHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stage_quotientHomeomorph_apply

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedCollar_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageRetainedCollar_passage

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stage_brokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stage_brokenEndAcceptance

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.base_brokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.base_brokenEndAcceptance

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.Trine` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineLeft

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineRight

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_val

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_stripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_trineCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.isOpenEmbedding_trineCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineCollarStrip_polygonClass

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_trineCollarStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stripClassWithLabels_trineCollarStrip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_strip

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_native_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_native_map

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_native

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_passage

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_chart

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_unaryPolygonStripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_unaryPolygonStripPoint

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedFace

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineRetained_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineRetained_class

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trine_quotientHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trine_quotientHomeomorph_apply

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedCollar_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineRetainedCollar_passage

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trine_brokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trine_brokenEndAcceptance

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.Consumer` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.neckParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.neckParameter

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.glue_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.glue_of_lt

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.continuousOn_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.continuousOn_glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.injOn_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.injOn_glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.unaryPolygonStripPoint_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.ClassFibreCollar.unaryPolygonStripPoint_glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stage_nativeStrip_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stage_nativeStrip_congr

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_one_div_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_one_div_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stageClassFibreCollar_glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.continuousOn_stageGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.continuousOn_stageGlue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.injOn_stageGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.injOn_stageGlue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.stage_gluingAtFace_of_classFibreCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.stage_gluingAtFace_of_classFibreCollar

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trine_nativeStrip_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trine_nativeStrip_congr

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_one_div_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_one_div_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trineClassFibreCollar_glue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.continuousOn_trineGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.continuousOn_trineGlue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.injOn_trineGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.injOn_trineGlue

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.trine_gluingAtFace_of_classFibreCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.trine_gluingAtFace_of_classFibreCollar

/-! ### `JainFirst.Unconditional.BrokenEndAcceptance.Selected` -/

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.common_stage_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.common_stage_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.common_trine_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.common_trine_radius

/-- info: 'JainFirst.Unconditional.BrokenEndAcceptance.common_brokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.BrokenEndAcceptance.common_brokenEndAcceptance
