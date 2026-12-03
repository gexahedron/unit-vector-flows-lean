module

import all JainFirst.Pairwise.TrineSpatialZeroRegularity
import all JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients
import all JainFirst.Pairwise.TrineSpatialBoundaryWeakChart
import all JainFirst.Pairwise.TrineSpatialZeroBoundary
import all JainFirst.Pairwise.TrineSpatialFeatureL2
import all JainFirst.Pairwise.TrineSpatialZeroEnergy
import all JainFirst.Pairwise.TrineSpatialZeroStrip
import all JainFirst.Pairwise.TrineSpatialZeroRepresentation
import all JainFirst.Pairwise.TrineHeightForwardIsolation

/-! Named theorem and helper axiom checks for the actual trine reconstruction.
The revision-wide audit separately checks all originating declarations,
including local instances, notation and generated declarations. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualDomain_mem_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualDomain_mem_of_tube

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualPrincipal_square_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualPrincipal_square_neg

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialJetBackground

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_reference_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_reference_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTube_map_boundary_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTube_map_boundary_support

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_smooth_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_smooth_interior

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientDomain

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.isOpen_trineSpatialChartAmbientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.isOpen_trineSpatialChartAmbientDomain

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.sphereInclusion_mem_trineSpatialChartAmbientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.sphereInclusion_mem_trineSpatialChartAmbientDomain

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartAmbientRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartAmbientRead

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartAmbientWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartAmbientWrite

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientRead_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientRead_derivative

/-- info: '_private.JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients.0.JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientWrite_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartAmbientWrite_derivative

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialChartHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartHamiltonian

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartPrincipal

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartHamiltonian

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartHamiltonianRHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialChartHamiltonianRHS

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal_sq

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialBoundary_adaptedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialBoundary_adaptedChart

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal_adapted_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChartPrincipal_adapted_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialChart_adapted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialChart_adapted_trace

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialBoundaryPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialBoundaryPrincipal

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialBoundaryRHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialBoundaryRHS

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialBoundaryPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialBoundaryPrincipal

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialBoundaryRHS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialBoundaryRHS

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_chartEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_chartEquation

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_isWeakCauchyRiemannOn_boundaryChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_isWeakCauchyRiemannOn_boundaryChart

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTube_fullBoundedValue_contDiffWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTube_fullBoundedValue_contDiffWithinAt

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_weak_smooth_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_weak_smooth_at_boundary

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_smooth_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_smooth_closedStrip

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualFeatureMap_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualFeatureMap_range_subset

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialResidualFeatureMap_fderivWithin_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialResidualFeatureMap_fderivWithin_longitudinal

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialFeature_longitudinal_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialFeature_longitudinal_decay

/-- info: 'JainFirst.Pairwise.TrineAmbient.memLp_trineSpatialFeature_longitudinal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.memLp_trineSpatialFeature_longitudinal_two

/-- info: 'JainFirst.Pairwise.TrineAmbient.memLp_trineSpatialTube_ambient_longitudinal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.memLp_trineSpatialTube_ambient_longitudinal_two

/-- info: 'JainFirst.Pairwise.TrineAmbient.trine_stripFiniteEnergy_of_longitudinal_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trine_stripFiniteEnergy_of_longitudinal_memLp

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTube_map_compact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTube_map_compact_boundary

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_core_and_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_core_and_equation

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSectionZeroStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSectionZeroStrip

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_strip

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_nonstationary_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_nonstationary_representation

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_uniform_forwardIsolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_uniform_forwardIsolation
