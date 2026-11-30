module

import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTube
import JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import JainFirst.Floer.V4.PairExistence.SpatialGramInverse
import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField

/-- info: 'JainFirst.Floer.V4.roundGraphAmbientTube_eq_rawTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphAmbientTube_eq_rawTube

/-- info: 'JainFirst.Floer.V4.contDiff_roundGraphAmbientTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_roundGraphAmbientTube

/-- info: 'JainFirst.Floer.V4.contMDiff_roundGraphRawTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contMDiff_roundGraphRawTube

/-- info: 'JainFirst.Floer.V4.hasDerivAt_roundGraphRawTube_direction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasDerivAt_roundGraphRawTube_direction_zero

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialDirection_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialDirection_eq_native

/-- info: 'JainFirst.Floer.V4.contDiff_roundGraphSpatialAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_roundGraphSpatialAmbient

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCompactTube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCompactTube_zero

/-- info: 'JainFirst.Floer.V4.continuous_roundGraphSpatialCompactTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_roundGraphSpatialCompactTube

/-- info: 'JainFirst.Floer.V4.contMDiffOn_roundGraphSpatialCompactTube_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contMDiffOn_roundGraphSpatialCompactTube_pullback

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialFiberDerivative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialFiberDerivative_zero

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialFiberDerivative_center_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialFiberDerivative_center_injective

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialCompactTube_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialCompactTube_radius

/-- info: 'JainFirst.Floer.V4.exists_sphereStripTransport_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_sphereStripTransport_certified

/-- info: 'JainFirst.Floer.V4.exists_stripProductTransport_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_stripProductTransport_certified

/-- info: 'JainFirst.Floer.V4.exists_heightGraphStripProductTransport_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_heightGraphStripProductTransport_certified

/-- info: 'JainFirst.Floer.V4.branePlaneInFrame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.branePlaneInFrame_mem

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPlanes_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPlanes_finrank

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCompactTube_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCompactTube_boundary

/-- info: 'JainFirst.Floer.V4.contMDiffOn_sphereProductNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contMDiffOn_sphereProductNormalize

/-- info: 'JainFirst.Floer.V4.sphereProductNormalize_mfderiv_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductNormalize_mfderiv_inclusion

/-- info: 'JainFirst.Floer.V4.spatialGramLeftInverse_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.spatialGramLeftInverse_apply

/-- info: 'JainFirst.Floer.V4.isOpen_spatialGramDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.isOpen_spatialGramDomain

/-- info: 'JainFirst.Floer.V4.contDiffOn_spatialGramLeftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_spatialGramLeftInverse

/-- info: 'JainFirst.Floer.V4.contDiffOn_spatialAmbientStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_spatialAmbientStructure

/-- info: 'JainFirst.Floer.V4.spatialAmbientStructure_apply_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.spatialAmbientStructure_apply_inclusion

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundSpatialAmbientStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundSpatialAmbientStructure

/-- info: 'JainFirst.Floer.V4.roundSpatialAmbientStructure_apply_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundSpatialAmbientStructure_apply_inclusion

/-- info: 'JainFirst.Floer.V4.exists_roundGraph_spatialStripTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraph_spatialStripTube

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialFeatureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialFeatureMap

/-- info: 'JainFirst.Floer.V4.isOpen_roundGraphSpatialCoefficientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.isOpen_roundGraphSpatialCoefficientDomain

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialCoefficientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialCoefficientDomain

/-- info: 'JainFirst.Floer.V4.sphereProductInclusion_mfderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductInclusion_mfderiv_apply

/-- info: 'JainFirst.Floer.V4.spatialAmbientHeightField_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.spatialAmbientHeightField_eq
