module

public import JainFirst.Floer.Cards.ClassInvariant3

/-!
# Declaration and axiom audit for CI3

The checks below print the complete signatures of the new public declarations and the
dependencies of the compressed germs, collars, compactified extensions and main theorem.
-/

#check @JainFirst.Floer.StripLikeEnd.exists_compressed_rectifiedTransition_closedBall

#check @JainFirst.Floer.stripLog
#check @JainFirst.Floer.continuousAt_stripLog
#check @JainFirst.Floer.differentiableAt_stripLog
#check @JainFirst.Floer.stripLog_re
#check @JainFirst.Floer.stripLog_im_mem
#check @JainFirst.Floer.stripLog_im_mem_Ioo
#check @JainFirst.Floer.stripExp_stripLog
#check @JainFirst.Floer.stripLog_stripExp
#check @JainFirst.Floer.stripExp_injOn
#check @JainFirst.Floer.tendsto_stripLog_re
#check @JainFirst.Floer.stripRectification
#check @JainFirst.Floer.stripRectification_involutive
#check @JainFirst.Floer.differentiable_stripRectification
#check @JainFirst.Floer.stripRectification_stripPoint
#check @JainFirst.Floer.compressedStripTransition
#check @JainFirst.Floer.compressedStripTransition_zero
#check @JainFirst.Floer.compressedStripTransition_of_ne
#check @JainFirst.Floer.exists_compressedStripTransition_germ
#check @JainFirst.Floer.StripLikeEnd.rectifiedTransition
#check @JainFirst.Floer.StripLikeEnd.exists_compressed_rectifiedTransition
#check @JainFirst.Floer.StripLikeEnd.exists_tendstoUniformlyOn_rectifiedTransition
#check @JainFirst.Floer.StripLikeEnd.exists_tendstoUniformlyOn_closedTransition
#check @JainFirst.Floer.StripLikeEnd.eventually_closedTransition_boundary_eq
#check @JainFirst.Floer.attachUniformEnd
#check @JainFirst.Floer.continuous_attachUniformEnd
#check @JainFirst.Floer.PolygonExpansion.endBoundary
#check @JainFirst.Floer.reflectedChordParameter
#check @JainFirst.Floer.continuous_reflectedChordParameter
#check @JainFirst.Floer.reflectedChordParameter_involutive
#check @JainFirst.Floer.StripLikeEnd.positivePoint
#check @JainFirst.Floer.StripLikeEnd.positivePoint_mem_surface
#check @JainFirst.Floer.StripLikeEnd.continuousOn_positivePoint
#check @JainFirst.Floer.PolygonExpansion.positiveEndMap
#check @JainFirst.Floer.PolygonExpansion.positiveEndMap_eq
#check @JainFirst.Floer.PolygonExpansion.continuousOn_positiveEndMap
#check @JainFirst.Floer.PolygonExpansion.tendstoUniformlyOn_positiveEndMap
#check @JainFirst.Floer.PolygonExpansion.endCollar
#check @JainFirst.Floer.PolygonExpansion.endCollar_zero
#check @JainFirst.Floer.PolygonExpansion.endCollar_of_ne
#check @JainFirst.Floer.PolygonData.exists_compact_core
#check @JainFirst.Floer.PolygonExpansion.endBoundary_injective
#check @JainFirst.Floer.PolygonExpansion.endBoundary_not_mem_range
#check @JainFirst.Floer.PolygonExpansion.mem_range_endCollar_of_mem_endHalfStrip
#check @JainFirst.Floer.PolygonExpansion.reparametrizedEndMap
#check @JainFirst.Floer.PolygonExpansion.tendstoUniformlyOn_reparametrizedEndMap
#check @JainFirst.Floer.PolygonExpansion.reparametrizedEndCollar
#check @JainFirst.Floer.PolygonExpansion.reparametrizedEndCollar_zero
#check @JainFirst.Floer.PolygonExpansion.reparametrizedEndCollar_of_ne
#check @JainFirst.Floer.PolygonExpansion.exists_affine_extension
#check @JainFirst.Floer.PolygonExpansion.exists_affine_homeomorph
#check @JainFirst.Floer.PolygonExpansion.mapsTo_sideSet_of_affine_homeomorph
#check @JainFirst.Floer.PolygonExpansion.exists_labelled_affine_homeomorph
#check @JainFirst.Floer.FloerGeometry.classInvariant

#print axioms JainFirst.Floer.StripLikeEnd.exists_compressed_rectifiedTransition
#print axioms JainFirst.Floer.StripLikeEnd.exists_tendstoUniformlyOn_closedTransition
#print axioms JainFirst.Floer.PolygonExpansion.endCollar
#print axioms JainFirst.Floer.PolygonExpansion.reparametrizedEndCollar
#print axioms JainFirst.Floer.PolygonExpansion.exists_affine_extension
#print axioms JainFirst.Floer.PolygonExpansion.exists_affine_homeomorph
#print axioms JainFirst.Floer.PolygonExpansion.mapsTo_sideSet_of_affine_homeomorph
#print axioms JainFirst.Floer.PolygonExpansion.exists_labelled_affine_homeomorph
#print axioms JainFirst.Floer.FloerGeometry.classInvariant

#print axioms JainFirst.Floer.StripLikeEnd.exists_compressed_rectifiedTransition_closedBall
