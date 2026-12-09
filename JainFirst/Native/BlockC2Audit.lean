module

public import JainFirst.Native.BlockC2Geometry
public import JainFirst.Native.BlockC2Classes
public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Native.BlockC2Area
public import JainFirst.Native.BlockC2RelativeNaturality
public import JainFirst.Native.BlockC2UpperArea
public import JainFirst.Native.BlockC2DiscIndices
public import JainFirst.Native.BlockC2BubbleGap
public import JainFirst.Native.BlockC2BoundaryCharts
public import JainFirst.Native.BlockC2Necks
public import JainFirst.Native.BlockC2Bubbles
public import JainFirst.Native.BlockC2Residual
public import JainFirst.Native.BlockC2Building
public import JainFirst.Native.BlockC2GhostDefect
public import JainFirst.Native.BlockC2OrientationCharts
public import JainFirst.Native.BlockC2SectionLinearization
public import JainFirst.Native.BlockC2EulerNumber
public import JainFirst.Native.BlockC2FieldLinearization
public import JainFirst.Native.BlockC2EulerTangent
public import JainFirst.Native.BlockC2EulerComplex
public import JainFirst.Native.BlockC2SphereChern
public import JainFirst.Native.BlockC2ProductChern

public import JainFirst.Native.BlockC2BoundaryJ
public import JainFirst.Native.BlockC2ClassArea
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.Native.BlockC2DiscArea
public import JainFirst.Native.BlockC2Higher
public import JainFirst.Native.BlockC2Limit
public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.Native.BlockC2MeanValue
public import JainFirst.Native.BlockC2RelativeLinearity
public import JainFirst.Native.BlockC2SmallEnergy
public import JainFirst.Native.BlockC2SphereAreaChern
public import JainFirst.Native.BlockC2SphereDegree
public import JainFirst.Native.BlockC2StripGap

/-!
# SLC2 exact signatures, axiom audit and remaining acceptance obligations

The following checks name actual proved declarations. They do not claim the
vertex-block strip milestone, stable extraction, exhaustive boundary, finite
actual strip counts, or `mu1_sq_eq`. The full source-contract ledger is retained
in `.lake/scratch_SLC2/OBSTRUCTIONS.txt`; verified source passages and hashes are
recorded in `.lake/scratch_SLC2/sources.json`.

C0: the labelled area normalization is independent of the Fredholm-index problem.
The predecessor's `energyIndexBound_of_energy_index_difference` still needs its
exact displayed energy/index difference premise, with `index` identified with
the actual full native strip Fredholm index. An area-defined integer cannot
silently substitute for that analytic index.

C1--C3: the actual whole-strip mean value gives a finite concentration set, an
actual target-valued limit and higher convergence on the same subsequence, up to
both closed edges. Local blow-up gives genuine bubble maps. Compatible maximal
rescalings, native level recovery and the full stable building remain open.

C4--C6: the neck estimate is uniform in the four corners and in neck length,
but whole-neck slice proximity and cut-speed decay must still be obtained from
maximal extraction. Bubble annular necks and integral labelled prisms remain.
Full-building accounting descent does not prove existence of limiting buildings.

C7: actual sphere area is two pi times the actual V2 Chern pairing; nonconstant
spheres have Chern number at least two. Exact SphereChernTwo 3 is proved.
Component index balance, positive strip indices, stable-ghost exclusion, exhaustive
face realization and the geometric compact one-manifold topology remain open.
The disc area and strip-gap modules below have their independent check receipts.

V2 now has `VertexBlockStripSliceAcceptance` and `CompactificationFibreAcceptance`;
the earlier all-arities scope mismatch has a unary target. The explicit ghost
examples now prove rejection by SPEC2's repaired stability and distinctness conditions.
They are not asserted to be limits of index-two strips. No interface is edited here.

The generic Euler-number proofs are small backports from the newer local Tau Ceti
clone. Original files and SHA-256 receipts are in `EulerBackports.json` in the
same scratch directory; no toolchain or dependency source is upgraded.
-/

#check @JainFirst.Native.Slice.Block.strip_cr_on_closedStrip
#print axioms JainFirst.Native.Slice.Block.strip_cr_on_closedStrip

#check @JainFirst.Native.Slice.Block.strip_isPseudoholomorphicOn
#print axioms JainFirst.Native.Slice.Block.strip_isPseudoholomorphicOn

#check @JainFirst.Native.Slice.Block.strip_metricEnergy_eq
#print axioms JainFirst.Native.Slice.Block.strip_metricEnergy_eq

#check @JainFirst.Native.Slice.Block.strip_metricEnergy_ne_top
#print axioms JainFirst.Native.Slice.Block.strip_metricEnergy_ne_top

#check @JainFirst.Native.Slice.Block.constantStrip_polygonClass_zero
#print axioms JainFirst.Native.Slice.Block.constantStrip_polygonClass_zero

#check @JainFirst.Native.Slice.Block.stationary_strip_polygonClass_zero
#print axioms JainFirst.Native.Slice.Block.stationary_strip_polygonClass_zero

#check @JainFirst.Native.Slice.Block.zeroEnergy_strip_polygonClass_zero
#print axioms JainFirst.Native.Slice.Block.zeroEnergy_strip_polygonClass_zero

#check @JainFirst.Native.Slice.Block.lowerSupportHomeomorph
#print axioms JainFirst.Native.Slice.Block.lowerSupportHomeomorph

#check @JainFirst.Native.Slice.Block.upperSupportHomeomorph
#print axioms JainFirst.Native.Slice.Block.upperSupportHomeomorph

#check @JainFirst.Native.Slice.Block.lowerSupportCharts
#print axioms JainFirst.Native.Slice.Block.lowerSupportCharts

#check @JainFirst.Native.Slice.Block.upperSupportCharts
#print axioms JainFirst.Native.Slice.Block.upperSupportCharts

#check @JainFirst.Native.Slice.Block.lowerSupport_isManifold
#print axioms JainFirst.Native.Slice.Block.lowerSupport_isManifold

#check @JainFirst.Native.Slice.Block.upperSupport_isManifold
#print axioms JainFirst.Native.Slice.Block.upperSupport_isManifold

#check @JainFirst.Native.Slice.Block.lowerSupportDiffeomorph
#print axioms JainFirst.Native.Slice.Block.lowerSupportDiffeomorph

#check @JainFirst.Native.Slice.Block.upperSupportDiffeomorph
#print axioms JainFirst.Native.Slice.Block.upperSupportDiffeomorph

#check @JainFirst.Native.Slice.Block.lowerSupportDiffeomorph_val
#print axioms JainFirst.Native.Slice.Block.lowerSupportDiffeomorph_val

#check @JainFirst.Native.Slice.Block.upperSupportDiffeomorph_val
#print axioms JainFirst.Native.Slice.Block.upperSupportDiffeomorph_val

#check @JainFirst.Native.Slice.Block.lowerSupport_lagrangian
#print axioms JainFirst.Native.Slice.Block.lowerSupport_lagrangian

#check @JainFirst.Native.Slice.Block.upperSupport_lagrangian
#print axioms JainFirst.Native.Slice.Block.upperSupport_lagrangian

#check @JainFirst.Native.Slice.Block.lowerSupport_range_eq_tangent
#print axioms JainFirst.Native.Slice.Block.lowerSupport_range_eq_tangent

#check @JainFirst.Native.Slice.Block.upperSupport_range_eq_tangent
#print axioms JainFirst.Native.Slice.Block.upperSupport_range_eq_tangent

#check @JainFirst.Native.Slice.Block.block_supports_transverse
#print axioms JainFirst.Native.Slice.Block.block_supports_transverse

#check @JainFirst.Native.Slice.Block.lowerSupport_compactSpace
#print axioms JainFirst.Native.Slice.Block.lowerSupport_compactSpace

#check @JainFirst.Native.Slice.Block.upperSupport_compactSpace
#print axioms JainFirst.Native.Slice.Block.upperSupport_compactSpace

#check @JainFirst.Native.Slice.Block.blockClassArea
#print axioms JainFirst.Native.Slice.Block.blockClassArea

#check @JainFirst.Native.Slice.Block.strip_energy_eq_classArea
#print axioms JainFirst.Native.Slice.Block.strip_energy_eq_classArea

#check @JainFirst.Native.Slice.Block.strip_energy_eq_of_class_eq
#print axioms JainFirst.Native.Slice.Block.strip_energy_eq_of_class_eq

#check @JainFirst.Native.Slice.Block.strip_energy_bound_in_class
#print axioms JainFirst.Native.Slice.Block.strip_energy_bound_in_class

#check @JainFirst.Native.Slice.Block.lower_disc_two_le_maslov
#print axioms JainFirst.Native.Slice.Block.lower_disc_two_le_maslov

#check @JainFirst.Native.Slice.Block.upper_disc_two_le_maslov
#print axioms JainFirst.Native.Slice.Block.upper_disc_two_le_maslov

#check @JainFirst.Native.Slice.Block.exists_pos_block_disc_area_gap
#print axioms JainFirst.Native.Slice.Block.exists_pos_block_disc_area_gap

#check @JainFirst.Native.Slice.Block.exists_pos_block_component_area_gap
#print axioms JainFirst.Native.Slice.Block.exists_pos_block_component_area_gap

#check @JainFirst.Native.Slice.Block.lower_finite_boundary_charts
#print axioms JainFirst.Native.Slice.Block.lower_finite_boundary_charts

#check @JainFirst.Native.Slice.Block.upper_finite_boundary_charts
#print axioms JainFirst.Native.Slice.Block.upper_finite_boundary_charts

#check @JainFirst.Native.Slice.Block.BlockNeckChart
#print axioms JainFirst.Native.Slice.Block.BlockNeckChart

#check @JainFirst.Native.Slice.Block.exists_uniform_block_neck_estimate
#print axioms JainFirst.Native.Slice.Block.exists_uniform_block_neck_estimate

#check @JainFirst.Native.Slice.Block.blockAmbient
#print axioms JainFirst.Native.Slice.Block.blockAmbient

#check @JainFirst.Native.Slice.Block.blockAmbient_isEmbedding
#print axioms JainFirst.Native.Slice.Block.blockAmbient_isEmbedding

#check @JainFirst.Native.Slice.Block.blockAmbient_smooth
#print axioms JainFirst.Native.Slice.Block.blockAmbient_smooth

#check @JainFirst.Native.Slice.Block.blockAmbient_isImmersion
#print axioms JainFirst.Native.Slice.Block.blockAmbient_isImmersion

#check @JainFirst.Native.Slice.Block.block_freezeSmooth
#print axioms JainFirst.Native.Slice.Block.block_freezeSmooth

#check @JainFirst.Native.Slice.Block.exists_block_bubble_of_boundary_blowup
#print axioms JainFirst.Native.Slice.Block.exists_block_bubble_of_boundary_blowup

#check @JainFirst.Native.Slice.Block.exists_block_sphere_of_interior_blowup
#print axioms JainFirst.Native.Slice.Block.exists_block_sphere_of_interior_blowup

#check @JainFirst.Native.Slice.Block.fullBuilding_realization
#print axioms JainFirst.Native.Slice.Block.fullBuilding_realization

#check @JainFirst.Native.Slice.Block.twoNodeGhostData
#print axioms JainFirst.Native.Slice.Block.twoNodeGhostData

#check @JainFirst.Native.Slice.Block.twoNodeGhostData_not_valid
#print axioms JainFirst.Native.Slice.Block.twoNodeGhostData_not_valid

#check @JainFirst.Native.Slice.Block.repeatedNodeGhostData
#print axioms JainFirst.Native.Slice.Block.repeatedNodeGhostData

#check @JainFirst.Native.Slice.Block.repeatedNodeGhostData_not_valid
#print axioms JainFirst.Native.Slice.Block.repeatedNodeGhostData_not_valid

#check @JainFirst.Native.Slice.Block.repeatedNodeGhostData_root_flags
#print axioms JainFirst.Native.Slice.Block.repeatedNodeGhostData_root_flags

#check @TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_one
#print axioms TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_one

#check @TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_neg_one
#print axioms TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_neg_one

#check @TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite
#print axioms TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite

#check @TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign
#print axioms TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign

#check @TauCeti.VectorBundleOrientation.exists_contMDiffSection_eulerClass_eq_sum_sign
#print axioms TauCeti.VectorBundleOrientation.exists_contMDiffSection_eulerClass_eq_sum_sign

#check @TauCeti.sectionLinearization_apply_eq_vectorFieldChartDerivative
#print axioms TauCeti.sectionLinearization_apply_eq_vectorFieldChartDerivative

#check @TauCeti.sectionLinearization_eq_vectorFieldChartDerivative
#print axioms TauCeti.sectionLinearization_eq_vectorFieldChartDerivative

#check @TauCeti.mdifferentiableAt_of_det_vectorFieldChartDerivative_ne_zero
#print axioms TauCeti.mdifferentiableAt_of_det_vectorFieldChartDerivative_ne_zero

#check @TauCeti.Manifold.Orientation.sectionIndex_eq_sign_det_vectorFieldChartDerivative
#print axioms TauCeti.Manifold.Orientation.sectionIndex_eq_sign_det_vectorFieldChartDerivative

#check @TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar
#print axioms TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar

#check @TauCeti.complexEulerClass_tangentSpace_eq_eulerClass
#print axioms TauCeti.complexEulerClass_tangentSpace_eq_eulerClass

#check @TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar
#print axioms TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar

#check @JainFirst.Native.Slice.Block.riemannSphereTangentChern
#print axioms JainFirst.Native.Slice.Block.riemannSphereTangentChern

#check @JainFirst.Native.Slice.Block.riemannSphere_tangentEuler_number
#print axioms JainFirst.Native.Slice.Block.riemannSphere_tangentEuler_number

#check @JainFirst.Native.Slice.Block.riemannSphere_tangentChern_even
#print axioms JainFirst.Native.Slice.Block.riemannSphere_tangentChern_even

#check @JainFirst.Native.Slice.Block.riemannSphere_tangentChern_two
#print axioms JainFirst.Native.Slice.Block.riemannSphere_tangentChern_two

#check @JainFirst.Native.Slice.Block.exists_small_block_slice_near_corner
#print axioms JainFirst.Native.Slice.Block.exists_small_block_slice_near_corner

#check @JainFirst.Native.Slice.Block.block_sphereProductChern_even
#print axioms JainFirst.Native.Slice.Block.block_sphereProductChern_even

#check @JainFirst.Native.Slice.Block.block_sphereProductChern_two
#print axioms JainFirst.Native.Slice.Block.block_sphereProductChern_two

#check @JainFirst.Native.Slice.Block.block_sphereChernTwo_v2
#print axioms JainFirst.Native.Slice.Block.block_sphereChernTwo_v2

#check @TauCeti.hasFDerivAt_comp_chartAt_symm_sectionLinearization

#print axioms TauCeti.hasFDerivAt_comp_chartAt_symm_sectionLinearization

#check @TauCeti.exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective

#print axioms TauCeti.exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective

#check @Bundle.Trivialization.hasFDerivAt_comp_chartAt_transHomeomorph_symm_sectionLinearization_id

#print axioms
  Bundle.Trivialization.hasFDerivAt_comp_chartAt_transHomeomorph_symm_sectionLinearization_id

#check @OpenPartialHomeomorph.sourceRestrict

#print axioms OpenPartialHomeomorph.sourceRestrict

#check @OpenPartialHomeomorph.sourceRestrict_apply

#print axioms OpenPartialHomeomorph.sourceRestrict_apply

#check @OpenPartialHomeomorph.isOpenEmbedding_sourceRestrict

#print axioms OpenPartialHomeomorph.isOpenEmbedding_sourceRestrict

#check @OpenPartialHomeomorph.sourceRestrict_preimage

#print axioms OpenPartialHomeomorph.sourceRestrict_preimage

#check @OpenPartialHomeomorph.localHomologyMap_sourceRestrict_localOrientationOfOrientedChart

#print axioms OpenPartialHomeomorph.localHomologyMap_sourceRestrict_localOrientationOfOrientedChart

#check @LinearIsometryEquiv.localHomologyMap_localOrientationOfOrientedChart_refl

#print axioms LinearIsometryEquiv.localHomologyMap_localOrientationOfOrientedChart_refl

#check @Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl

#print axioms Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl

#check @OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart

#print axioms OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart

#check @OpenPartialHomeomorph.mem_refl_source
#print axioms OpenPartialHomeomorph.mem_refl_source

#check @JainFirst.Native.Slice.Block.exists_uniform_block_neck_vanishing
#print axioms JainFirst.Native.Slice.Block.exists_uniform_block_neck_vanishing

#check @JainFirst.Native.Slice.Block.exists_block_residual_subseq
#print axioms JainFirst.Native.Slice.Block.exists_block_residual_subseq

#check @JainFirst.Native.Slice.Block.block_residual_mass_removal
#print axioms JainFirst.Native.Slice.Block.block_residual_mass_removal

#check @JainFirst.Native.Slice.Block.relativeHomologyFunctional_naturality
#print axioms JainFirst.Native.Slice.Block.relativeHomologyFunctional_naturality

#check @JainFirst.Native.Slice.Block.smoothRelativePairMap
#print axioms JainFirst.Native.Slice.Block.smoothRelativePairMap

#check @JainFirst.Native.Slice.Block.continuousRelativePairMap
#print axioms JainFirst.Native.Slice.Block.continuousRelativePairMap

#check @JainFirst.Native.Slice.Block.relativeArea_naturality
#print axioms JainFirst.Native.Slice.Block.relativeArea_naturality

#check @JainFirst.Native.Slice.Block.triangleCoordinates_pullback_form
#print axioms JainFirst.Native.Slice.Block.triangleCoordinates_pullback_form

#check @JainFirst.Native.Slice.Block.blockUpperRelativeArea
#print axioms JainFirst.Native.Slice.Block.blockUpperRelativeArea

#check @JainFirst.Native.Slice.Block.block_upper_relativeArea_eq_trine
#print axioms JainFirst.Native.Slice.Block.block_upper_relativeArea_eq_trine

#check @JainFirst.Native.Slice.Block.block_upper_relativeArea_eq_pi_mul_maslov
#print axioms JainFirst.Native.Slice.Block.block_upper_relativeArea_eq_pi_mul_maslov

#check @JainFirst.Native.Slice.Block.block_boundaryStructures_identify_J0
#print axioms JainFirst.Native.Slice.Block.block_boundaryStructures_identify_J0

#check @JainFirst.Native.Slice.Block.block_classArea_disc_upper
#print axioms JainFirst.Native.Slice.Block.block_classArea_disc_upper

#check @JainFirst.Native.Slice.Block.block_classArea_disc_lower
#print axioms JainFirst.Native.Slice.Block.block_classArea_disc_lower

#check @JainFirst.Native.Slice.Block.block_classArea_disc_period
#print axioms JainFirst.Native.Slice.Block.block_classArea_disc_period

#check @JainFirst.Native.Slice.Block.polygonClass_map_disc
#print axioms JainFirst.Native.Slice.Block.polygonClass_map_disc

#check @JainFirst.Native.Slice.Block.block_lower_disc_area_eq_pi_mul_maslov
#print axioms JainFirst.Native.Slice.Block.block_lower_disc_area_eq_pi_mul_maslov

#check @JainFirst.Native.Slice.Block.block_upper_disc_area_eq_pi_mul_maslov
#print axioms JainFirst.Native.Slice.Block.block_upper_disc_area_eq_pi_mul_maslov

#check @JainFirst.Native.Slice.Block.block_lower_disc_two_pi_le_area
#print axioms JainFirst.Native.Slice.Block.block_lower_disc_two_pi_le_area

#check @JainFirst.Native.Slice.Block.block_upper_disc_two_pi_le_area
#print axioms JainFirst.Native.Slice.Block.block_upper_disc_two_pi_le_area

#check @JainFirst.Native.Slice.Block.exists_block_higher_concentration_subseq
#print axioms JainFirst.Native.Slice.Block.exists_block_higher_concentration_subseq

#check @JainFirst.Native.Slice.Block.blockAmbient_isometry
#print axioms JainFirst.Native.Slice.Block.blockAmbient_isometry

#check @JainFirst.Native.Slice.Block.exists_block_native_concentration_subseq
#print axioms JainFirst.Native.Slice.Block.exists_block_native_concentration_subseq

#check @JainFirst.Native.Slice.Block.blockLowerRelativeArea
#print axioms JainFirst.Native.Slice.Block.blockLowerRelativeArea

#check @JainFirst.Native.Slice.Block.blockLowerComplexPair
#print axioms JainFirst.Native.Slice.Block.blockLowerComplexPair

#check @JainFirst.Native.Slice.Block.block_lower_relativeArea_eq_equator
#print axioms JainFirst.Native.Slice.Block.block_lower_relativeArea_eq_equator

#check @JainFirst.Native.Slice.Block.block_lower_maslov_eq_equator
#print axioms JainFirst.Native.Slice.Block.block_lower_maslov_eq_equator

#check @JainFirst.Native.Slice.Block.block_lower_relativeArea_eq_pi_mul_maslov
#print axioms JainFirst.Native.Slice.Block.block_lower_relativeArea_eq_pi_mul_maslov

#check @JainFirst.Native.Slice.Block.exists_block_edge_meanValue
#print axioms JainFirst.Native.Slice.Block.exists_block_edge_meanValue

#check @JainFirst.Native.Slice.Block.exists_block_strip_meanValue
#print axioms JainFirst.Native.Slice.Block.exists_block_strip_meanValue

#check @JainFirst.Native.Slice.Block.exists_block_concentration_subseq
#print axioms JainFirst.Native.Slice.Block.exists_block_concentration_subseq

#check @JainFirst.Native.Slice.Block.relativeArea_add
#print axioms JainFirst.Native.Slice.Block.relativeArea_add

#check @JainFirst.Native.Slice.Block.exists_block_small_energy_gradient_bound
#print axioms JainFirst.Native.Slice.Block.exists_block_small_energy_gradient_bound

#check @JainFirst.Native.Slice.Block.blockSphereClass
#print axioms JainFirst.Native.Slice.Block.blockSphereClass

#check @JainFirst.Native.Slice.Block.block_sphere_area_eq_two_pi_mul_chern
#print axioms JainFirst.Native.Slice.Block.block_sphere_area_eq_two_pi_mul_chern

#check @JainFirst.Native.Slice.Block.block_sphere_two_le_chern
#print axioms JainFirst.Native.Slice.Block.block_sphere_two_le_chern

#check @JainFirst.Native.Slice.Block.sphereChernHomologyFunctor
#print axioms JainFirst.Native.Slice.Block.sphereChernHomologyFunctor

#check @JainFirst.Native.Slice.Block.riemannSphereOrientation
#print axioms JainFirst.Native.Slice.Block.riemannSphereOrientation

#check @JainFirst.Native.Slice.Block.liftedRiemannSphereTangentChern
#print axioms JainFirst.Native.Slice.Block.liftedRiemannSphereTangentChern

#check @JainFirst.Native.Slice.Block.riemannSphere_degree
#print axioms JainFirst.Native.Slice.Block.riemannSphere_degree

#check @JainFirst.Native.Slice.Block.riemannSphere_liftedChern_mapFundamentalClass
#print axioms JainFirst.Native.Slice.Block.riemannSphere_liftedChern_mapFundamentalClass

#check @JainFirst.Native.Slice.Block.riemannSphere_integral_eq_four_pi_mul_degree
#print axioms JainFirst.Native.Slice.Block.riemannSphere_integral_eq_four_pi_mul_degree

#check @JainFirst.Native.Slice.Block.riemannSphere_integral_eq_two_pi_mul_tangentChern
#print axioms JainFirst.Native.Slice.Block.riemannSphere_integral_eq_two_pi_mul_tangentChern

#check @JainFirst.Native.Slice.Block.block_simplyConnected
#print axioms JainFirst.Native.Slice.Block.block_simplyConnected

#check @JainFirst.Native.Slice.Block.block_strip_energy_difference_mem_pi
#print axioms JainFirst.Native.Slice.Block.block_strip_energy_difference_mem_pi

#check @JainFirst.Native.Slice.Block.exists_block_nonstationary_strip_energy_gap
#print axioms JainFirst.Native.Slice.Block.exists_block_nonstationary_strip_energy_gap

#check @JainFirst.Native.Slice.Block.blockLowerLabelClass
#print axioms JainFirst.Native.Slice.Block.blockLowerLabelClass

#check @JainFirst.Native.Slice.Block.blockUpperLabelClass
#print axioms JainFirst.Native.Slice.Block.blockUpperLabelClass
