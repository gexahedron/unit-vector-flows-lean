module

public import JainFirst.Unconditional.Polygon.Caps.Excision.Parameters
public import JainFirst.Unconditional.Polygon.Caps.Excision.Cutoffs
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripEndMaps
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCompact
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripPolygon
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripTransport
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapEnds
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapData
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapInput
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapOutput
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapSelected
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapCommutator
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCommutator
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripIdentities
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripHalves
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCross
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCrossCap

/-!
# Axiom audit for the strip half of the excision of node `linear-excision`

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) and (12.3). Every exported declaration of the
modules owned by agent `excision-strips` (`Parameters`, `Cutoffs`, `Strip*`) depends at most on `propext`,
`Classical.choice`, `Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.SelectedCapPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.SelectedCapPaths

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionThreshold

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.standardCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.standardCut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_excisionCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_excisionCut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.start_add_four_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.start_add_four_lt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.four_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.four_lt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.five_lt_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.five_lt_L

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.L_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.L_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fredholm_index_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fredholm_index_prodMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capSourceSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capSourceSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capTargetSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capTargetSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_isFredholm_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_isFredholm_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capOperator₂_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capSourceSpace_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capSourceSpace_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capTargetSpace_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capTargetSpace_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripW1p_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripW1p_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripSourceSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripSourceSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripTargetSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripTargetSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isFredholm_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isFredholm_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOperator₄_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripSourceSpace_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripSourceSpace_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripTargetSpace_completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripTargetSpace_completeSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCosSin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCosSin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionAngle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionCos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionCos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionSin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionSin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionCosSin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_excisionCosSin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionAngle_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_sq_add_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_sq_add_sin_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCos_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionSin_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.abs_excisionCos_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.abs_excisionCos_le_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.abs_excisionSin_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.abs_excisionSin_le_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionSin_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionSin_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCos_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCos_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCosSin_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCosSin_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCosSin_subset_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCosSin_subset_Ioo

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_excisionCos_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_excisionCos_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_excisionSin_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_excisionSin_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_fderiv_excisionCos_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_fderiv_excisionCos_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_fderiv_excisionSin_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_fderiv_excisionSin_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_fderiv_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_fderiv_excision

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_fderiv_excisionCosSin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_bound_fderiv_excisionCosSin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_bounded_tailFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_bounded_tailFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.TailCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.TailCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.sinTailCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.sinTailCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.sinTailCutoff_χ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.sinTailCutoff_χ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_tailFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_tailFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_C_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_C_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_Ci_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_Ci_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tailFrame_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_continuousOn_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_continuousOn_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_endChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_endChart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endReadX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endReadX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endReadY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endReadY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endReadX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endReadX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_pi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_endInterior_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_endInterior_of_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripWindow

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_stripWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_stripWindow

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripWindow_subset_neckWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripWindow_subset_neckWindow

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_compact_stripValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_compact_stripValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polySinCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polySinCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polySinCutoff_χ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polySinCutoff_χ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.neckValueCoeff_eq_zero_of_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.neckValueCoeff_eq_zero_of_fderiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polyStripValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polyStripValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₁₄_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₁₄_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_polyStripValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_polyStripValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₁₄_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₁₄_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_neg_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_neg_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_eq_add

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_preimage_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_preimage_openStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_mem_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_mem_openStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_mem_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_mem_closedStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.measurePreserving_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.measurePreserving_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShiftHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShiftHomeomorph

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuous_shiftWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuous_shiftWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftWeight_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_shiftWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_shiftWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateLp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateLp_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateLp_translateLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateLp_translateLp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripJet_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripJet_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateJetLp_mapsTo_core

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateW

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateW_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateW_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.translateW_translateW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.translateW_translateW

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.withWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.withWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.withWeight_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.withWeight_measure

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.withWeight_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.withWeight_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_withWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_withWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightChange_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightChange_mapsTo_core

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightChange

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightChange_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightChange_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capProfile_abs_le_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capProfile_abs_le_of_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capDepth_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capDepth_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.abs_capWeightExponent_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.abs_capWeightExponent_sub_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.centeredStrip_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.centeredStrip_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWeightExponent_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWeightExponent_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedRadius_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapDisplacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapDisplacement

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputRadius_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputExtension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputExtension

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputExtension_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputExtension_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapDisplacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapDisplacement

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.abs_capProfile_shift_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.abs_capProfile_shift_sub_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exp_mul_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exp_mul_le_of_abs_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_weightRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_weightRatio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight_contDiffOn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapWeight_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_cylindrical

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWeight_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWeight_ratio_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputInv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputInv_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_contDiffOn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_cylindrical

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWeight_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWeight_ratio_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCosCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCosCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_stripCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiff_stripCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_capCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_capCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_stripCosFrame_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_stripCosFrame_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCosFrame_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_capCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_capCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_L_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_L_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_shift_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_shift_gt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_valid'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_valid'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_cylindrical'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapData_cylindrical'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapSide

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFrame_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFrame_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFrame_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftRead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftRead

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftWrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftWrite

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapToShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapToShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFromShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapFromShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapEnd_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.notMem_endInterior_stripShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.notMem_endInterior_stripShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.strip_chartCoordinate_of_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.strip_chartCoordinate_of_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_strip'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_strip'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_endImage_shiftedInputCapEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_endImage_shiftedInputCapEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapRead_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapRead_ratio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWrite_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWrite_ratio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapShiftWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCap_chartCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCap_chartCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapInverse_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedInputCapInverse_continuousOn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioV

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioInvV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_inputCapRatioInvV

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.opMul_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.opMul_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapWriteY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetSign_stripFibreJetField_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetSign_stripFibreJetField_reflect

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_stripCosFrameRev_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_stripCosFrameRev_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_valid'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_valid'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_cylindrical'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapData_cylindrical'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_outputCapRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_outputCapRatio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_outputCapRatioInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_outputCapRatioInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapSide

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapFrame_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapFrame_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftRead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftRead

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftWrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftWrite

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapToShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapToShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapFromShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapFromShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.swap_reflect_planes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.swap_reflect_planes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.reflect_swap_planes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.reflect_swap_planes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteX

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripReflectShift_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripReflectShift_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapEnd_pt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_reflect_reflectShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripShift_reflect_reflectShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_reflectShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_reflectShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.notMem_endInterior_reflectShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.notMem_endInterior_reflectShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCap_chartCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCap_chartCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_endImage_shiftedOutputCapEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_endImage_shiftedOutputCapEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_strip'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapWeight_strip'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapRead_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapRead_ratio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWrite_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWrite_ratio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapShiftWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteX_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteX_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapInverse_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.shiftedOutputCapInverse_continuousOn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapWriteY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapBase

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapBase

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.ρ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.ρ_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadInY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadInY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadOutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadOutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadIn_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadIn_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadOut_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadOut_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadInY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadInY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capReadOutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capReadOutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capStripValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capStripValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capStripValue_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capStripValue_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_capStripValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_capStripValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capSymbol_stripCosFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capSymbol_stripCosFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capSymbol_stripCosFrameRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capSymbol_stripCosFrameRev

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_strip_of_ae_inputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_strip_of_ae_inputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapCommutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapCommutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuous_capStripValue'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuous_capStripValue'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapCommutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapCommutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStrip_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStrip_weight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_strip_of_ae_outputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_strip_of_ae_outputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapCommutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapCommutator_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapCommutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapCommutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.one_le_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionCut.one_le_ρ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_ae_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_ae_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_ae_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCommutator₂₄_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame_eq_windowFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrame_eq_windowFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev_eq_windowFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripCosFrameRev_eq_windowFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiable_windowFrame_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiable_windowFrame_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_sin_sq_add_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_sin_sq_add_cos_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_cos_sq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_cos_sq_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_windowFrame_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_windowFrame_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capStripRatio_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapStripRatio_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_notMem_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_notMem_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.sin_tsupport_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.sin_tsupport_Ioi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.start_lt_ρ_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.start_lt_ρ_sub_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_stripB₄₁_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄_stripB₄₁_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄_stripB₄₂_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOne₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOne₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_stripB₄₁Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₁₄Y_stripB₄₁Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae_succ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripA₂₄Y_stripB₄₂Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripOne₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripOne₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_inputCap_of_ae_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_inputCap_of_ae_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.ae_outputCap_of_ae_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.ae_outputCap_of_ae_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_stripA₁₄_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_stripA₁₄_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_stripA₁₄Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_stripA₁₄Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_capReadIn_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_capReadIn_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_capReadOut_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_capReadOut_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_capReadInY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_capReadInY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_capReadOutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_capReadOutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_windowFrame_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_windowFrame_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar_right

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.windowFrame_comp_scalar_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cosSin_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cosSin_tsupport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capNeckRegion_subset_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capNeckRegion_subset_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepDepth_add_one_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepDepth_add_one_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cosSin_jet_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cosSin_jet_eq_zero_of_notMem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_capReadIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_capReadIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_capReadOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteX_capReadOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_stripA₂₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁_stripA₂₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCosSin_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCosSin_eq_zero_of_notMem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_capReadInY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_capReadInY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_capReadOutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endWriteY_capReadOutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_stripA₂₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₁Y_stripA₂₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_chartCoordinate_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_chartCoordinate_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.notMem_neck_of_notMem_endInterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.notMem_neck_of_notMem_endInterior

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_stripA₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteIn_stripA₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_stripA₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOut_stripA₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂_stripA₁₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂_stripA₁₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_stripA₁₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteInY_stripA₁₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_stripA₁₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capWriteOutY_stripA₁₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y_stripA₁₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripB₄₂Y_stripA₁₄Y
