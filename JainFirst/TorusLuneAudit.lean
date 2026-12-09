module

public import JainFirst.TorusLuneGraph

/-!
# Declaration signatures and axiom audit for the geometric two-torus placement

This module audits the proved placement declarations. It makes no assertion about
native holomorphic-strip counts, evaluation regularity, or continuation classes.

The geometric existence theorem assumes finite vertex and edge types, a nonempty
edge type, cubicity, looplessness, and a positive parameter bound. Its five native
map-transversality conclusions use `MapPairTransverse`, whose definition is printed
below. The chosen pencil also avoids the common vertex and edge support, by the
odd-vertex pole calculation. A separate general theorem excludes arbitrary-support
source--source triples under actual disjointness, as in the root contradiction.

TORUS2 remains open: smooth regular values of native disc evaluation (roughly
0.8--1.8k additional lines after native moduli charts); the complete native lune
classification, areas, twisted weights and Koszul identification (4--8k after
native index theory); inverse continuation classes and identification of the
specific Theorem C module action (1--2.5k after continuation/gluing and module
Yoneda); the first-order native generator-map count (1.2--3k after lune
classification and coherent mixed operations). These estimates are provisional
and exclude shared analytic foundations. None of those claims is a hypothesis
silently supplied by an abstract structure here.
-/

set_option format.width 100
set_option pp.universes false



#print JainFirst.TorusLune.MapPairTransverse

#check @JainFirst.TorusLune.common_pencil_edge_obstruction
#print axioms JainFirst.TorusLune.common_pencil_edge_obstruction

#check @JainFirst.TorusLune.not_common_pencil_triple_avoidance
#print axioms JainFirst.TorusLune.not_common_pencil_triple_avoidance

#check @JainFirst.TorusLune.separatingRotation_apply
#print axioms JainFirst.TorusLune.separatingRotation_apply

#check @JainFirst.TorusLune.image_circle
#print axioms JainFirst.TorusLune.image_circle

#check @JainFirst.TorusLune.mem_circle_secondCircle_iff
#print axioms JainFirst.TorusLune.mem_circle_secondCircle_iff

#check @JainFirst.TorusLune.mem_circle_secondCircle_iff_corner
#print axioms JainFirst.TorusLune.mem_circle_secondCircle_iff_corner

#check @JainFirst.TorusLune.card_circle_secondCircle
#print axioms JainFirst.TorusLune.card_circle_secondCircle

#check @JainFirst.TorusLune.image_productTorus
#print axioms JainFirst.TorusLune.image_productTorus

#check @JainFirst.TorusLune.card_product_corners
#print axioms JainFirst.TorusLune.card_product_corners

#check @JainFirst.TorusLune.corner_abscissa_ne_zero
#print axioms JainFirst.TorusLune.corner_abscissa_ne_zero

#check @JainFirst.TorusLune.parameter_eq_of_corner
#print axioms JainFirst.TorusLune.parameter_eq_of_corner

#check @JainFirst.TorusLune.exists_rotation_avoiding_finite
#print axioms JainFirst.TorusLune.exists_rotation_avoiding_finite

#check @JainFirst.TorusLune.exists_rotation_no_triples
#print axioms JainFirst.TorusLune.exists_rotation_no_triples

#check @JainFirst.TorusLune.sphereRotation_val
#print axioms JainFirst.TorusLune.sphereRotation_val

#check @JainFirst.TorusLune.sphereRotation_mul
#print axioms JainFirst.TorusLune.sphereRotation_mul

#check @JainFirst.TorusLune.image_second_cliffordTorus
#print axioms JainFirst.TorusLune.image_second_cliffordTorus

#check @JainFirst.TorusLune.common_rotation_vertex_iff
#print axioms JainFirst.TorusLune.common_rotation_vertex_iff

#check @JainFirst.TorusLune.common_rotation_edge_iff
#print axioms JainFirst.TorusLune.common_rotation_edge_iff

#check @JainFirst.TorusLune.card_common_rotation_vertex
#print axioms JainFirst.TorusLune.card_common_rotation_vertex

#check @JainFirst.TorusLune.card_common_rotation_edge
#print axioms JainFirst.TorusLune.card_common_rotation_edge

#check @JainFirst.TorusLune.postcompose_transverse
#print axioms JainFirst.TorusLune.postcompose_transverse

#check @JainFirst.TorusLune.circle_second_tangent_eq_zero
#print axioms JainFirst.TorusLune.circle_second_tangent_eq_zero

#check @JainFirst.TorusLune.secondEquations_eq_zero_iff
#print axioms JainFirst.TorusLune.secondEquations_eq_zero_iff

#check @JainFirst.TorusLune.secondEquations_differentiable
#print axioms JainFirst.TorusLune.secondEquations_differentiable

#check @JainFirst.TorusLune.mvfderiv_secondEquations
#print axioms JainFirst.TorusLune.mvfderiv_secondEquations

#check @JainFirst.TorusLune.mvfderiv_secondEquations_toLinearMap
#print axioms JainFirst.TorusLune.mvfderiv_secondEquations_toLinearMap

#check @JainFirst.TorusLune.torus_tangent_isCompl
#print axioms JainFirst.TorusLune.torus_tangent_isCompl

#check @JainFirst.TorusLune.torus_mvfderiv_isCompl
#print axioms JainFirst.TorusLune.torus_mvfderiv_isCompl

#check @JainFirst.TorusLune.contMDiff_firstParam
#print axioms JainFirst.TorusLune.contMDiff_firstParam

#check @JainFirst.TorusLune.firstParam_derivative_injective
#print axioms JainFirst.TorusLune.firstParam_derivative_injective

#check @JainFirst.TorusLune.firstParam_range_le_kernel
#print axioms JainFirst.TorusLune.firstParam_range_le_kernel

#check @JainFirst.TorusLune.coprod_surjective_of_injective_of_disjoint
#print axioms JainFirst.TorusLune.coprod_surjective_of_injective_of_disjoint

#check @JainFirst.TorusLune.range_le_kernel_of_zero_comp
#print axioms JainFirst.TorusLune.range_le_kernel_of_zero_comp

#check @JainFirst.TorusLune.range_secondParam
#print axioms JainFirst.TorusLune.range_secondParam

#check @JainFirst.TorusLune.contMDiff_secondParam
#print axioms JainFirst.TorusLune.contMDiff_secondParam

#check @JainFirst.TorusLune.secondParam_derivative_injective
#print axioms JainFirst.TorusLune.secondParam_derivative_injective

#check @JainFirst.TorusLune.secondParam_range_le_kernel
#print axioms JainFirst.TorusLune.secondParam_range_le_kernel

#check @JainFirst.TorusLune.tiltedParam_secondParam_transverse
#print axioms JainFirst.TorusLune.tiltedParam_secondParam_transverse

#check @JainFirst.TorusLune.mapPairTransverse_iff
#print axioms JainFirst.TorusLune.mapPairTransverse_iff

#check @JainFirst.TorusLune.MapPairTransverse.postcompose
#print axioms JainFirst.TorusLune.MapPairTransverse.postcompose

#check @JainFirst.TorusLune.range_rotated_vertexParam
#print axioms JainFirst.TorusLune.range_rotated_vertexParam

#check @JainFirst.TorusLune.range_rotated_edgeParam
#print axioms JainFirst.TorusLune.range_rotated_edgeParam

#check @JainFirst.TorusLune.pencil_vertex_edge_no_triple
#print axioms JainFirst.TorusLune.pencil_vertex_edge_no_triple

#check @JainFirst.TorusLune.exists_double_tilt_geometric
#print axioms JainFirst.TorusLune.exists_double_tilt_geometric

#check @JainFirst.TorusLune.no_vertex_edge_triple_of_disjoint
#print axioms JainFirst.TorusLune.no_vertex_edge_triple_of_disjoint

#check @JainFirst.TorusLune.vertex_edge_transverse_of_disjoint
#print axioms JainFirst.TorusLune.vertex_edge_transverse_of_disjoint
