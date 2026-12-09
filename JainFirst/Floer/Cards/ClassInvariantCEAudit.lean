module

import JainFirst.Floer.Cards.ClassInvariantEnds
import JainFirst.Floer.Cards.ClassInvariantAsymptotics
import JainFirst.Floer.Cards.ClassInvariantExtension
import JainFirst.Floer.Cards.ClassInvariantCompressed

/-!
Exact signatures and axiom dependencies for the CE class-invariance contribution.
-/

open JainFirst.Floer

#check @StripLikeEnd.differentiableOn_complexFun
#print axioms StripLikeEnd.differentiableOn_complexFun

#check @StripLikeEnd.injOn_complexFun
#print axioms StripLikeEnd.injOn_complexFun

#check @StripLikeEnd.mapsTo_complexFun_interior
#print axioms StripLikeEnd.mapsTo_complexFun_interior

#check @StripLikeEnd.eventually_mem_endImage
#print axioms StripLikeEnd.eventually_mem_endImage

#check @StripLikeEnd.eventually_closedTransition_spec
#print axioms StripLikeEnd.eventually_closedTransition_spec

#check @StripLikeEnd.eventually_closedTransition_not_mem_compact
#print axioms StripLikeEnd.eventually_closedTransition_not_mem_compact

#check @StripLikeEnd.eventually_closedTransition_length
#print axioms StripLikeEnd.eventually_closedTransition_length

#check @StripLikeEnd.eventually_ne_zero_closedTransition_re
#print axioms StripLikeEnd.eventually_ne_zero_closedTransition_re

#check @StripLikeEnd.eventually_closedTransition_boundary
#print axioms StripLikeEnd.eventually_closedTransition_boundary

#check @StripLikeEnd.isOpen_transitionSource
#print axioms StripLikeEnd.isOpen_transitionSource

#check @StripLikeEnd.closedComplexTransition_eq_transition
#print axioms StripLikeEnd.closedComplexTransition_eq_transition

#check @StripLikeEnd.differentiableAt_transition
#print axioms StripLikeEnd.differentiableAt_transition

#check @StripLikeEnd.differentiableAt_closedComplexTransition
#print axioms StripLikeEnd.differentiableAt_closedComplexTransition

#check @StripLikeEnd.eventually_mem_transitionSource
#print axioms StripLikeEnd.eventually_mem_transitionSource

#check @StripLikeEnd.eventually_differentiableAt_transition
#print axioms StripLikeEnd.eventually_differentiableAt_transition

#check @StripLikeEnd.eventually_differentiableAt_closedComplexTransition
#print axioms StripLikeEnd.eventually_differentiableAt_closedComplexTransition

#check @StripLikeEnd.differentiableOn_transition
#print axioms StripLikeEnd.differentiableOn_transition

#check @StripLikeEnd.complexFun_transition
#print axioms StripLikeEnd.complexFun_transition

#check @tendstoUniformlyOn_stripExp
#print axioms tendstoUniformlyOn_stripExp

#check @stripExp_im_nonneg
#print axioms stripExp_im_nonneg

#check @tendstoUniformlyOn_sub_stripPoint_of_hasDerivAt
#print axioms tendstoUniformlyOn_sub_stripPoint_of_hasDerivAt

#check @exists_pos_hasDerivAt_schwarzReflection
#print axioms exists_pos_hasDerivAt_schwarzReflection

#check @tendstoUniformlyOn_re_im_of_sub_stripPoint
#print axioms tendstoUniformlyOn_re_im_of_sub_stripPoint

#check @exists_tendstoUniformlyOn_strip_translation
#print axioms exists_tendstoUniformlyOn_strip_translation

#check @DiscAutomorphism.inv_puncture
#print axioms DiscAutomorphism.inv_puncture

#check @FilledPolygon.map_eq_comp_of_reparametrization
#print axioms FilledPolygon.map_eq_comp_of_reparametrization

#check @complexEndHalfStrip
#print axioms complexEndHalfStrip

#check @StripLikeEnd.complexFun
#print axioms StripLikeEnd.complexFun

#check @StripLikeEnd.closedTransition
#print axioms StripLikeEnd.closedTransition

#check @StripLikeEnd.closedComplexTransition
#print axioms StripLikeEnd.closedComplexTransition

#check @StripLikeEnd.transitionSource
#print axioms StripLikeEnd.transitionSource

#check @StripLikeEnd.transition
#print axioms StripLikeEnd.transition

#check @stripPoint
#print axioms stripPoint

#check @stripExp
#print axioms stripExp

#check @DiscAutomorphism.surfaceHomeomorph
#print axioms DiscAutomorphism.surfaceHomeomorph

#check @PolygonExpansion.rangeReparametrization
#print axioms PolygonExpansion.rangeReparametrization

#check @eventually_boundary_eq_of_tendstoUniformlyOn_im
#print axioms eventually_boundary_eq_of_tendstoUniformlyOn_im

#check @StripLikeEnd.exists_tendstoUniformlyOn_translation_of_compressed
#print axioms StripLikeEnd.exists_tendstoUniformlyOn_translation_of_compressed

#check @PolygonExpansion.homeomorphOfExtensions
#print axioms PolygonExpansion.homeomorphOfExtensions
