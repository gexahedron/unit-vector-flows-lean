module

import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalCompatibility
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalAlgebra
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialSectionChart
import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryChartCoefficients
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialJetRegularity
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundarySupport

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialRead_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialRead_apply

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialPrincipal

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialZerothResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialZerothResidual

/-- info: 'JainFirst.Floer.V4.StripProductTransport.tangentFromModel_eval₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.StripProductTransport.tangentFromModel_eval₂

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentreFrame_eval₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentreFrame_eval₂

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialVertical_eq_centreFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialVertical_eq_centreFrame

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPlanes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPlanes_isLagrangian

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialVertical_eq_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialVertical_eq_tube

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialHorizontal_eq_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialHorizontal_eq_tube

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_pair

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialZerothResidual_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialZerothResidual_eq_pair

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentreComplex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentreComplex_apply

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentreComplex_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentreComplex_compatible

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_centreComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_centreComplex

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialCentrePrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialCentrePrincipal

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialCentrePrincipal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialCentrePrincipal_bound

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialTube_frame_symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialTube_frame_symm_zero

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPrincipal_square_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPrincipal_square_neg

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCoefficientDomain_mem_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCoefficientDomain_mem_of_tube

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPrincipal_fullBoundedValue_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPrincipal_fullBoundedValue_sq

/-- info: 'JainFirst.Floer.V4.exists_roundGraphBoundary_adaptedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphBoundary_adaptedChart

/-- info: 'JainFirst.Floer.V4.graphAxisAmbientVelocity_eq_heightField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphAxisAmbientVelocity_eq_heightField

/-- info: 'JainFirst.Floer.V4.hamiltonianVectorField_mem_graphTangentAt_of_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hamiltonianVectorField_mem_graphTangentAt_of_axis

/-- info: 'JainFirst.Floer.V4.graphTangentAt_iff_exists_compatible_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphTangentAt_iff_exists_compatible_axis

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialVertical_eq_edgeFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialVertical_eq_edgeFrame

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatialTraceSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatialTraceSpan

/-- info: 'JainFirst.Floer.V4.exists_roundGraph_spatialSectionChart_of_jetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraph_spatialSectionChart_of_jetBackground

/-- info: 'JainFirst.Floer.V4.roundGraphHeight_chordGraphNeighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeight_chordGraphNeighborhoods

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_spatialSectionCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_spatialSectionCharts

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundSpatialChartPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundSpatialChartPrincipal

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundSpatialChartHeightField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundSpatialChartHeightField

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundSpatialChartHamiltonianRHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundSpatialChartHamiltonianRHS

/-- info: 'JainFirst.Floer.V4.roundSpatialChartPrincipal_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundSpatialChartPrincipal_sq

/-- info: 'JainFirst.Floer.V4.roundSpatialChartPrincipal_adapted_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundSpatialChartPrincipal_adapted_zero

/-- info: 'JainFirst.Floer.V4.roundSpatialChart_adapted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundSpatialChart_adapted_trace

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetAt

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetBackground

/-- info: 'JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetBackground_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_roundGraphSpatialJetBackground_open

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialTube_map_boundary_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialTube_map_boundary_support
