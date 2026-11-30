module

import JainFirst.Floer.V4.PairExistence.SpherePairRotation
import JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import JainFirst.Floer.V4.PairExistence.StripParameterInverse
import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
import JainFirst.Floer.V4.PairExistence.CompactStripPlateau
import JainFirst.Floer.V4.PairExistence.ActualTrineRotationAxes
import JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import JainFirst.Floer.V4.PairExistence.StripSphereTransport
import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import JainFirst.Floer.V4.PairExistence.GraphAxisConjugation
import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
import JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
import JainFirst.Floer.V4.PairExistence.StripProductTransport
import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure

/-- info: 'JainFirst.Floer.V4.contDiffOn_spherePairRotationMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_spherePairRotationMatrix

/-- info: 'JainFirst.Floer.V4.sphereRotation_spherePairRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereRotation_spherePairRotation

/-- info: 'JainFirst.Floer.V4.spherePairRotationMatrix_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.spherePairRotationMatrix_self

/-- info: 'JainFirst.Floer.V4.sphereRotationAxis_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereRotationAxis_cross

/-- info: 'JainFirst.Floer.V4.trineRotationAxis_of_common_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.trineRotationAxis_of_common_axis

/-- info: 'JainFirst.Floer.V4.contDiff_trineRotationAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_trineRotationAxis

/-- info: 'JainFirst.Floer.V4.contDiffOn_finiteStripParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_finiteStripParameter

/-- info: 'JainFirst.Floer.V4.stripParameter_finiteStripParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripParameter_finiteStripParameter

/-- info: 'JainFirst.Floer.V4.contDiff_stripParameter_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_stripParameter_val

/-- info: 'JainFirst.Floer.V4.chordIntervalLerp_val_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordIntervalLerp_val_mem_Ioo

/-- info: 'JainFirst.Floer.V4.rotationPairDenominator_ne_zero_of_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.rotationPairDenominator_ne_zero_of_dist_lt

/-- info: 'JainFirst.Floer.V4.sphereTransportMatrix_mem_specialOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereTransportMatrix_mem_specialOrthogonal

/-- info: 'JainFirst.Floer.V4.sphereTransportMatrix_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereTransportMatrix_mulVec

/-- info: 'JainFirst.Floer.V4.sphereTransportMatrix_eq_one_of_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereTransportMatrix_eq_one_of_eq_const

/-- info: 'JainFirst.Floer.V4.contDiffOn_sphereTransportMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_sphereTransportMatrix

/-- info: 'JainFirst.Floer.V4.continuous_sphereTransportMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_sphereTransportMatrix

/-- info: 'JainFirst.Floer.V4.exists_sphereTransportSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_sphereTransportSubdivision

/-- info: 'JainFirst.Floer.V4.contDiff_compactStripPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_compactStripPlateau

/-- info: 'JainFirst.Floer.V4.compactStripPlateau_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.compactStripPlateau_mem_Ioo

/-- info: 'JainFirst.Floer.V4.continuous_chordIntervalPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_chordIntervalPlateau

/-- info: 'JainFirst.Floer.V4.trineLevel_differential_mem_momentKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.trineLevel_differential_mem_momentKernel

/-- info: 'JainFirst.Floer.V4.exists_trineLevel_infinitesimalRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_trineLevel_infinitesimalRotation

/-- info: 'JainFirst.Floer.V4.exists_trineLevel_commonRotationAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_trineLevel_commonRotationAxis

/-- info: 'JainFirst.Floer.V4.trineLevel_raw_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.trineLevel_raw_coordinates

/-- info: 'JainFirst.Floer.V4.sphereRawTangent_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereRawTangent_dotProduct

/-- info: 'JainFirst.Floer.V4.vertexBraneParam_mfderiv_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.vertexBraneParam_mfderiv_dart

/-- info: 'JainFirst.Floer.V4.exists_vertexBraneParam_rotationAxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_vertexBraneParam_rotationAxes

/-- info: 'JainFirst.Floer.V4.trineRotationAxis_on_vertexBraneParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.trineRotationAxis_on_vertexBraneParam

/-- info: 'JainFirst.Floer.V4.graphAxisRotation_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphAxisRotation_coordinates

/-- info: 'JainFirst.Floer.V4.hasDerivAt_graphAxisRotation_coordinate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasDerivAt_graphAxisRotation_coordinate_zero

/-- info: 'JainFirst.Floer.V4.graphAxisRotation_mem_graphLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphAxisRotation_mem_graphLabels

/-- info: 'JainFirst.Floer.V4.exists_sphereStripTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_sphereStripTransport

/-- info: 'JainFirst.Floer.V4.hasFDerivAt_fiberDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasFDerivAt_fiberDerivative

/-- info: 'JainFirst.Floer.V4.exists_compact_fiberDerivative_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_compact_fiberDerivative_radius

/-- info: 'JainFirst.Floer.V4.sphereRawTangent_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereRawTangent_mfderiv

/-- info: 'JainFirst.Floer.V4.sphereRawTangent_sphereRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereRawTangent_sphereRotation

/-- info: 'JainFirst.Floer.V4.norm_cast_mfderiv_sphereRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.norm_cast_mfderiv_sphereRotation

/-- info: 'JainFirst.Floer.V4.graphAxisRotation_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphAxisRotation_equivariant

/-- info: 'JainFirst.Floer.V4.graphRotation_mulVec_inv_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphRotation_mulVec_inv_mulVec

/-- info: 'JainFirst.Floer.V4.graphAxisRotation_smul_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphAxisRotation_smul_axis

/-- info: 'JainFirst.Floer.V4.contDiff_sphereAxisAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_sphereAxisAmbient

/-- info: 'JainFirst.Floer.V4.contMDiff_graphAxisRotation_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contMDiff_graphAxisRotation_joint

/-- info: 'JainFirst.Floer.V4.spatialFiberBoundary_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.spatialFiberBoundary_tangentAt

/-- info: 'JainFirst.Floer.V4.contDiff_graphBraneRotationAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_graphBraneRotationAxis

/-- info: 'JainFirst.Floer.V4.graphBraneRotationAxis_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBraneRotationAxis_cross

/-- info: 'JainFirst.Floer.V4.graphBraneRotationAxis_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBraneRotationAxis_compatible

/-- info: 'JainFirst.Floer.V4.exists_stripProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_stripProductTransport

/-- info: 'JainFirst.Floer.V4.StripProductTransport.rotation_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.StripProductTransport.rotation_base_eq

/-- info: 'JainFirst.Floer.V4.exists_roundGraphHeight_stripProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphHeight_stripProductTransport

/-- info: 'JainFirst.Floer.V4.roundProduct_fiberDerivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundProduct_fiberDerivative_eq

/-- info: 'JainFirst.Floer.V4.exists_compact_roundProduct_fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_compact_roundProduct_fiberChart

/-- info: 'JainFirst.Floer.V4.heightGraphStripStraightenedMap_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.heightGraphStripStraightenedMap_forward

/-- info: 'JainFirst.Floer.V4.heightGraphStripStraightenedMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.heightGraphStripStraightenedMap_smooth

/-- info: 'JainFirst.Floer.V4.exists_heightGraphStripProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_heightGraphStripProductTransport

/-- info: 'JainFirst.Floer.V4.graphBraneRotationAxis_compatible_of_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBraneRotationAxis_compatible_of_tangentAt

/-- info: 'JainFirst.Floer.V4.graphBlendedRotationAxis_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBlendedRotationAxis_cross

/-- info: 'JainFirst.Floer.V4.graphBlendedRotationAxis_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBlendedRotationAxis_lower

/-- info: 'JainFirst.Floer.V4.graphBlendedRotationAxis_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBlendedRotationAxis_upper

/-- info: 'JainFirst.Floer.V4.StripProductTransport.tangentFromModel_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.StripProductTransport.tangentFromModel_intertwines

/-- info: 'JainFirst.Floer.V4.StripProductTransport.norm_tangentFromModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.StripProductTransport.norm_tangentFromModel
