module

public import JainFirst.NativeInterface.V2.All

/-!
# SPEC2 signatures and axiom audit

V1 `Audit` is unchanged. The first group consists of proved declarations; the second
group consists of acceptance definitions only. Their axiom reports do not prove them.
The generated receipt is `V2/verification.txt`; every open conditional hypothesis is
visible in the printed signatures and enumerated in the source-contract appendix.
-/

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.proofs true

#check JainFirst.NativeInterface.V2.hamiltonianFlow_zero
#check JainFirst.NativeInterface.V2.HamiltonianFlow.eq_id_of_zero
#check JainFirst.NativeInterface.V2.collapse_not_hamiltonianFlow
#check JainFirst.NativeInterface.V2.nondegeneratePair_zero
#check JainFirst.NativeInterface.V2.not_completionRealization_of_subsingleton
#check JainFirst.NativeInterface.V2.ChordDecayAcceptance.exists_rate
#check JainFirst.NativeInterface.V2.not_stripIndexRealization_zero_orbit
#check JainFirst.NativeInterface.V2.PolygonIndexRealization.dimension
#check JainFirst.NativeInterface.V2.not_plumbingRealization_empty
#check JainFirst.NativeInterface.V2.Coherent.matchesEnds
#check JainFirst.NativeInterface.V2.not_convergenceRealization_of_disagreement
#check JainFirst.NativeInterface.V2.finite_rigid_of_finiteRealizedClasses
#check JainFirst.NativeInterface.V2.rigidFiniteness_of_finiteRealizedClasses
#check JainFirst.NativeInterface.V2.bubbleInclusive_of_compactification
#check JainFirst.NativeInterface.V2.SphereChernTwo.ne_one
#check JainFirst.NativeInterface.V2.graphBranes_support
#check JainFirst.NativeInterface.V2.graphBranes_embedded
#check JainFirst.NativeInterface.V2.graphBranesOnFin_support
#check JainFirst.NativeInterface.V2.graphBranesOnFin_embedded
#check JainFirst.NativeInterface.V2.graphBranes_valid
#check JainFirst.NativeInterface.V2.graph_edge_finite_evaluation
#check JainFirst.NativeInterface.V2.graph_edge_potential_zero
#check JainFirst.NativeInterface.V2.local_common_monotonicity
#check JainFirst.NativeInterface.V2.local_minimal_maslov_bounds
#check JainFirst.NativeInterface.V2.not_coupledAnnularBoundary_one_node
#check JainFirst.NativeInterface.V2.not_familyTopologyAcceptance_of_disagreement
#check JainFirst.NativeInterface.V2.normalization_disc_evaluation_eq
#check JainFirst.NativeInterface.V2.smoothingWeight_eq
#check JainFirst.NativeInterface.V2.exponentFact
#check JainFirst.NativeInterface.V2.vertexBlock_identityFlow
#check JainFirst.NativeInterface.V2.vertexBlock_finiteChords
#print JainFirst.NativeInterface.V2.VertexBlockStripSliceAcceptance
#print JainFirst.NativeInterface.V2.MarkedPolygonUnitSliceAcceptance
#print JainFirst.NativeInterface.V2.AnnulusSliceAcceptance
#print JainFirst.NativeInterface.V2.GraphApplicationAcceptance
#print JainFirst.NativeInterface.V2.AllNormalizationTransportAcceptance
#print JainFirst.NativeInterface.V2.ApplicationAcceptance
#print JainFirst.NativeInterface.V2.NativeCurvatureZeroAcceptance
#print JainFirst.NativeInterface.V2.CoherentRegularityAcceptance
#print JainFirst.NativeInterface.V2.PairRegularityAcceptance
#print JainFirst.NativeInterface.V2.NativeRegularityAcceptance
#print JainFirst.NativeInterface.V2.CompactificationAcceptance
#print JainFirst.NativeInterface.V2.FamilyBoundaryAcceptance
#print JainFirst.NativeInterface.V2.CountProblem.IndexRealization
#print JainFirst.NativeInterface.V2.IncidenceAnalyticAcceptance

#print axioms JainFirst.NativeInterface.V2.hamiltonianFlow_zero
#print axioms JainFirst.NativeInterface.V2.HamiltonianFlow.eq_id_of_zero
#print axioms JainFirst.NativeInterface.V2.collapse_not_hamiltonianFlow
#print axioms JainFirst.NativeInterface.V2.nondegeneratePair_zero
#print axioms JainFirst.NativeInterface.V2.not_completionRealization_of_subsingleton
#print axioms JainFirst.NativeInterface.V2.ChordDecayAcceptance.exists_rate
#print axioms JainFirst.NativeInterface.V2.not_stripIndexRealization_zero_orbit
#print axioms JainFirst.NativeInterface.V2.PolygonIndexRealization.dimension
#print axioms JainFirst.NativeInterface.V2.not_plumbingRealization_empty
#print axioms JainFirst.NativeInterface.V2.Coherent.matchesEnds
#print axioms JainFirst.NativeInterface.V2.not_convergenceRealization_of_disagreement
#print axioms JainFirst.NativeInterface.V2.finite_rigid_of_finiteRealizedClasses
#print axioms JainFirst.NativeInterface.V2.rigidFiniteness_of_finiteRealizedClasses
#print axioms JainFirst.NativeInterface.V2.bubbleInclusive_of_compactification
#print axioms JainFirst.NativeInterface.V2.SphereChernTwo.ne_one
#print axioms JainFirst.NativeInterface.V2.graphBranes_support
#print axioms JainFirst.NativeInterface.V2.graphBranes_embedded
#print axioms JainFirst.NativeInterface.V2.graphBranesOnFin_support
#print axioms JainFirst.NativeInterface.V2.graphBranesOnFin_embedded
#print axioms JainFirst.NativeInterface.V2.graphBranes_valid
#print axioms JainFirst.NativeInterface.V2.graph_edge_finite_evaluation
#print axioms JainFirst.NativeInterface.V2.graph_edge_potential_zero
#print axioms JainFirst.NativeInterface.V2.local_common_monotonicity
#print axioms JainFirst.NativeInterface.V2.local_minimal_maslov_bounds
#print axioms JainFirst.NativeInterface.V2.not_coupledAnnularBoundary_one_node
#print axioms JainFirst.NativeInterface.V2.not_familyTopologyAcceptance_of_disagreement
#print axioms JainFirst.NativeInterface.V2.normalization_disc_evaluation_eq
#print axioms JainFirst.NativeInterface.V2.smoothingWeight_eq
#print axioms JainFirst.NativeInterface.V2.exponentFact
#print axioms JainFirst.NativeInterface.V2.vertexBlock_identityFlow
#print axioms JainFirst.NativeInterface.V2.vertexBlock_finiteChords
#print axioms JainFirst.NativeInterface.V2.VertexBlockStripSliceAcceptance
#print axioms JainFirst.NativeInterface.V2.MarkedPolygonUnitSliceAcceptance
#print axioms JainFirst.NativeInterface.V2.AnnulusSliceAcceptance
#print axioms JainFirst.NativeInterface.V2.GraphApplicationAcceptance
#print axioms JainFirst.NativeInterface.V2.AllNormalizationTransportAcceptance
#print axioms JainFirst.NativeInterface.V2.ApplicationAcceptance
#print axioms JainFirst.NativeInterface.V2.NativeCurvatureZeroAcceptance
#print axioms JainFirst.NativeInterface.V2.CoherentRegularityAcceptance
#print axioms JainFirst.NativeInterface.V2.PairRegularityAcceptance
#print axioms JainFirst.NativeInterface.V2.NativeRegularityAcceptance
#print axioms JainFirst.NativeInterface.V2.CompactificationAcceptance
#print axioms JainFirst.NativeInterface.V2.FamilyBoundaryAcceptance
#print axioms JainFirst.NativeInterface.V2.CountProblem.IndexRealization
#print axioms JainFirst.NativeInterface.V2.IncidenceAnalyticAcceptance
