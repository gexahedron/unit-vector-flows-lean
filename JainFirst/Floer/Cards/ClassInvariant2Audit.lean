module

public import JainFirst.Floer.Cards.ClassInvariant2
public import JainFirst.Floer.Cards.ClassInvariant2Ends

/-!
# Declaration and axiom audit for the second class-invariance contribution

The exact signatures below include the geometric extension premise of the conditional
`ClassInvariant` result. The end-chart properness and the source chain comparison have no
unproved analytic premises.
-/

#check @JainFirst.Floer.radialEdge
#check @JainFirst.Floer.boundarySector_face_zero
#check @JainFirst.Floer.boundarySector_face_one
#check @JainFirst.Floer.boundarySector_face_two
#check @JainFirst.Floer.d_simplexChain_boundarySector
#check @JainFirst.Floer.d_simplexChain_path
#check @JainFirst.Floer.boundaryArc_zero
#check @JainFirst.Floer.boundaryArc_one
#check @JainFirst.Floer.d_sum_boundarySector
#check @JainFirst.Floer.PolygonExpansion.sideArc_one
#check @JainFirst.Floer.PolygonExpansion.sideArc_zero
#check @JainFirst.Floer.PolygonExpansion.fundamentalChain
#check @JainFirst.Floer.PolygonExpansion.d_fundamentalChain
#check @JainFirst.Floer.FilledPolygon.ambientChain_eq_map

#check @JainFirst.Floer.exactAt_two_homotopyCofiber
#check @JainFirst.Floer.polygonClass_boundary_injective
#check @JainFirst.Floer.exactAt_coproduct
#check @JainFirst.Floer.polygonClass_boundary_injective_of_contractibleSpace

#check @JainFirst.Floer.boundaryArc_injective
#check @JainFirst.Floer.isEmbedding_boundaryArc
#check @JainFirst.Floer.PolygonExpansion.sideArc_angleBounds
#check @JainFirst.Floer.PolygonExpansion.sideSet
#check @JainFirst.Floer.PolygonExpansion.sideParam
#check @JainFirst.Floer.PolygonExpansion.sideHomeomorph
#check @JainFirst.Floer.PolygonExpansion.contractibleSpace_sideSet
#check @JainFirst.Floer.contractibleSpace_closedDisc

#check @JainFirst.PolygonClass.labelRestriction
#check @JainFirst.PolygonClass.labelledMap
#check @JainFirst.PolygonClass.map
#check @JainFirst.PolygonClass.map_ofChains
#check @JainFirst.PolygonClass.labelledMap_side

#check @JainFirst.Floer.PolygonExpansion.conedClass
#check @JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_conedClass
#check @JainFirst.Floer.PolygonExpansion.map_conedClass
#check @JainFirst.Floer.PolygonExpansion.boundary_conedClass
#check @JainFirst.Floer.PolygonExpansion.sourceClass
#check @JainFirst.Floer.PolygonExpansion.sourceClass_eq
#check @JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_of_sourceChange

#check @JainFirst.Floer.StripLikeEnd.surfaceMap
#check @JainFirst.Floer.StripLikeEnd.isProperMap_surfaceMap
#check @JainFirst.Floer.StripLikeEnd.isClosedEmbedding_surfaceMap
#check @JainFirst.Floer.StripLikeEnd.isEmbedding_restrict_toFun
#check @JainFirst.Floer.StripLikeEnd.continuousOn_invFunOn_toFun
#check @JainFirst.Floer.StripLikeEnd.continuousOn_closedTransition
#check @JainFirst.Floer.StripLikeEnd.injOn_closedTransition

#check @JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_of_affine_extension
#check @JainFirst.Floer.FloerGeometry.classInvariant_of_affine_extensions

#print axioms JainFirst.Floer.d_simplexChain_boundarySector
#print axioms JainFirst.Floer.PolygonExpansion.d_fundamentalChain
#print axioms JainFirst.Floer.polygonClass_boundary_injective_of_contractibleSpace
#print axioms JainFirst.PolygonClass.map_ofChains
#print axioms JainFirst.Floer.PolygonExpansion.sourceClass_eq
#print axioms JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_of_sourceChange
#print axioms JainFirst.Floer.StripLikeEnd.isProperMap_surfaceMap
#print axioms JainFirst.Floer.StripLikeEnd.continuousOn_invFunOn_toFun
#print axioms JainFirst.Floer.StripLikeEnd.continuousOn_closedTransition
#print axioms JainFirst.Floer.StripLikeEnd.injOn_closedTransition
#print axioms JainFirst.Floer.FilledPolygon.polygonClassWithLabels_eq_of_affine_extension
#print axioms JainFirst.Floer.FloerGeometry.classInvariant_of_affine_extensions
