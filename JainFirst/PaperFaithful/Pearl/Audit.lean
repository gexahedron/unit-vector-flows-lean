module

public import JainFirst.PaperFaithful.Pearl.FiniteCounts
public import JainFirst.PaperFaithful.Pearl.Evaluation
public import JainFirst.PaperFaithful.Pearl.Classical
public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.PaperFaithful.Pearl.Capping
public import JainFirst.PaperFaithful.Pearl.SourceStatements
public import JainFirst.PaperFaithful.Pearl.Torus
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
public import JainFirst.PaperFaithful.Pearl.Graph
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PaperFaithful.Pearl.Capping
import all JainFirst.PaperFaithful.Pearl.SourceStatements
import all JainFirst.PaperFaithful.Pearl.Torus
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.Graph
import all JainFirst.PSSComparison
import all JainFirst.PSSClassCounts

/-!
# Lane T / PSS signature and dependency receipt

This audit imports only the new PSS lane and its dependencies. It prints every public
signature and every public declaration's dependencies, including all main conditional
implications. The open acceptance bodies are printed below. It assumes no source
assertion, native realization, or analytic acceptance in order to run the audit.
-/

public noncomputable section

set_option pp.universes true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

#check @JainFirst.PaperFaithful.Pearl.OperationFamily
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.FiniteFibres
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.counts
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.counts_coefficient
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.exists_configuration_of_coefficient_ne_zero
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.RigidIndex
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.classIndex_of_rigidIndex
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.Broken
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.brokenClass
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.broken_count
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.BrokenBoundaryEven
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.boundaryIdentity_of_brokenBoundaryEven
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.BoundaryRealization
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.brokenBoundaryEven_of_boundaryRealization
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.boundaryIdentity_of_boundaryRealization
#check @JainFirst.PaperFaithful.Pearl.BC12IntegralBoundaryCycle
#check @JainFirst.PaperFaithful.Pearl.boundaryCycle_modTwo
#check @JainFirst.PaperFaithful.Pearl.TriangleEvaluationFibre
#check @JainFirst.PaperFaithful.Pearl.triangleEvaluationClass
#check @JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle
#check @JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle_eq
#check @JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle_common
#check @JainFirst.PaperFaithful.Pearl.triangleSweep_pairing
#check @JainFirst.PaperFaithful.Pearl.triangle_firstEntry_eq_evaluationCycle
#check @JainFirst.PaperFaithful.Pearl.TriangleNullaryRealization
#check @JainFirst.PaperFaithful.Pearl.triangleCurvature_of_nullaryRealization
#check @JainFirst.PaperFaithful.Pearl.TriangleNullaryEvaluationFibre
#check @JainFirst.PaperFaithful.Pearl.triangleNullaryEvaluationClass
#check @JainFirst.PaperFaithful.Pearl.TriangleNullaryComparison
#check @JainFirst.PaperFaithful.Pearl.triangleCurvature_of_nullaryComparison
#check @JainFirst.PaperFaithful.Pearl.TriangleMarkedCycleComparison
#check @JainFirst.PaperFaithful.Pearl.TriangleFirstIncidence
#check @JainFirst.PaperFaithful.Pearl.triangleFirstDifferential_of_markedIncidence
#check @JainFirst.PaperFaithful.Pearl.ZeroExponentSupport
#check @JainFirst.PaperFaithful.Pearl.weightedLaurent_coeff_zero
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.PositiveClasses
#check @JainFirst.PaperFaithful.Pearl.OperationFamily.zeroExponentSupport_of_positiveClasses
#check @JainFirst.PaperFaithful.Pearl.trineCohomologyBasis
#check @JainFirst.PaperFaithful.Pearl.exists_trine_degreeOne_ne_zero
#check @JainFirst.PaperFaithful.Pearl.TrineMorseParity
#check @JainFirst.PaperFaithful.Pearl.TrineCupAtZeroClass
#check @JainFirst.PaperFaithful.Pearl.triangleClassicalMorse_of_zeroClass
#check @JainFirst.PaperFaithful.Pearl.triangleClassicalCup_of_zeroClass
#check @JainFirst.PaperFaithful.Pearl.MapFamily
#check @JainFirst.PaperFaithful.Pearl.MapFamily.FiniteFibres
#check @JainFirst.PaperFaithful.Pearl.MapFamily.map
#check @JainFirst.PaperFaithful.Pearl.MapFamily.map_entry
#check @JainFirst.PaperFaithful.Pearl.MapFamily.basedMap
#check @JainFirst.PaperFaithful.Pearl.MapFamily.basedMap_entry
#check @JainFirst.PaperFaithful.Pearl.MapFamily.entry_eq_of_compactification
#check @JainFirst.PaperFaithful.Pearl.DifferentialMatricesAgree
#check @JainFirst.PaperFaithful.Pearl.isoOfDifferentialMatrices
#check @JainFirst.PaperFaithful.Pearl.ComparisonData
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.FiniteFibres
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.forwardMap
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.reverseMap
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.pearlHomotopyMap
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.chordHomotopyMap
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.BoundaryAcceptance
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.homotopyEquiv
#check @JainFirst.PaperFaithful.Pearl.ComparisonData.specializedHomotopyEquiv
#check @JainFirst.PaperFaithful.Pearl.periodicComparison_of_countedAcceptance
#check @JainFirst.PaperFaithful.Pearl.periodicComparison_symm_of_countedAcceptance
#check @JainFirst.PaperFaithful.Pearl.cappedClass_weight
#check @JainFirst.PaperFaithful.Pearl.classCount_capping
#check @JainFirst.PaperFaithful.Pearl.MapFamily.recap
#check @JainFirst.PaperFaithful.Pearl.MapFamily.recap_finite
#check @JainFirst.PaperFaithful.Pearl.MapFamily.recap_map_entry
#check @JainFirst.PaperFaithful.Pearl.positiveDiscClasses
#check @JainFirst.PaperFaithful.Pearl.BC12PositiveCoefficients
#check @JainFirst.PaperFaithful.Pearl.BC12ClassCoefficients
#check @JainFirst.PaperFaithful.Pearl.BC12DifferentialAssertion
#check @JainFirst.PaperFaithful.Pearl.BC12MinimalStructuralAssertion
#check @JainFirst.PaperFaithful.Pearl.BC12MinimalPositivity
#check @JainFirst.PaperFaithful.Pearl.BC12_characterSpecialization_monomial
#check @JainFirst.PaperFaithful.Pearl.BC12CanonicalComparisonAssertion
#check @JainFirst.PaperFaithful.Pearl.BuhovskyCoefficients
#check @JainFirst.PaperFaithful.Pearl.BuhovskyLeibnizAssertion
#check @JainFirst.PaperFaithful.Pearl.BuhovskyFirstPageCupAssertion
#check @JainFirst.PaperFaithful.Pearl.criticalHemispherePair_zero
#check @JainFirst.PaperFaithful.Pearl.CliffordGenerator
#check @JainFirst.PaperFaithful.Pearl.CliffordUnaryIncidence
#check @JainFirst.PaperFaithful.Pearl.cliffordDifferential_zero_of_incidence
#check @JainFirst.PaperFaithful.Pearl.homologyEquivOfZeroDifferential
#check @JainFirst.PaperFaithful.Pearl.cliffordHomologyEquiv_of_incidence
#check @JainFirst.PaperFaithful.Pearl.cliffordEven_nonzero_of_incidence
#check @JainFirst.PaperFaithful.Pearl.BoundaryData
#check @JainFirst.PaperFaithful.Pearl.BoundaryData.Accepted
#check @JainFirst.PaperFaithful.Pearl.BoundaryData.boundaryIdentity
#check @JainFirst.PaperFaithful.Pearl.TriangleData
#check @JainFirst.PaperFaithful.Pearl.triangleDegreeOne
#check @JainFirst.PaperFaithful.Pearl.triangleDegreeOne_ne_zero
#check @JainFirst.PaperFaithful.Pearl.TriangleAccepted
#check @JainFirst.PaperFaithful.Pearl.TriangleData.index
#check @JainFirst.PaperFaithful.Pearl.TriangleData.boundaryIdentity
#check @JainFirst.PaperFaithful.Pearl.TriangleData.curvature
#check @JainFirst.PaperFaithful.Pearl.TriangleData.firstDifferential
#check @JainFirst.PaperFaithful.Pearl.TriangleData.classicalMorse
#check @JainFirst.PaperFaithful.Pearl.TriangleData.classicalCup
#check @JainFirst.PaperFaithful.Pearl.AntidiagonalData
#check @JainFirst.PaperFaithful.Pearl.AntidiagonalAccepted
#check @JainFirst.PaperFaithful.Pearl.AntidiagonalData.index
#check @JainFirst.PaperFaithful.Pearl.AntidiagonalData.boundaryIdentity
#check @JainFirst.PaperFaithful.Pearl.localTrineLift
#check @JainFirst.PaperFaithful.Pearl.triangleComplex
#check @JainFirst.PaperFaithful.Pearl.antidiagonalComplex
#check @JainFirst.PaperFaithful.Pearl.triangle_operations_zero_of_accepted
#check @JainFirst.PaperFaithful.Pearl.triangle_even_nonzero_of_accepted
#check @JainFirst.PaperFaithful.Pearl.antidiagonal_even_nonzero_of_accepted
#check @JainFirst.PaperFaithful.Pearl.localPearlModels_of_countedPSS
#check @JainFirst.PaperFaithful.Pearl.sourceSelfNonzero_of_countedLocalPSS
#check @JainFirst.PaperFaithful.Pearl.CountedLocalModels
#check @JainFirst.PaperFaithful.Pearl.localPearlModels_of_countedLocalModels
#check @JainFirst.PaperFaithful.Pearl.graphLocalPearlModels_of_countedLocalModels
#check @JainFirst.PaperFaithful.Pearl.graphSourceSelfNonzero_of_countedLocalModels
#check @JainFirst.PaperFaithful.Pearl.graphSourceGeometry
#check @JainFirst.PaperFaithful.Pearl.graphSourceCharacter
#check @JainFirst.PaperFaithful.Pearl.graphSourceCharacter_apply
#check @JainFirst.PaperFaithful.Pearl.SourceCountedLocalModels
#check @JainFirst.PaperFaithful.Pearl.graphLocalPearlModels_of_sourceCountedLocalModels

#print JainFirst.PaperFaithful.Pearl.OperationFamily.RigidIndex
#print JainFirst.PaperFaithful.Pearl.OperationFamily.BoundaryRealization
#print JainFirst.PaperFaithful.Pearl.OperationFamily.PositiveClasses
#print JainFirst.PaperFaithful.Pearl.TriangleNullaryRealization
#print JainFirst.PaperFaithful.Pearl.TriangleNullaryComparison
#print JainFirst.PaperFaithful.Pearl.TriangleMarkedCycleComparison
#print JainFirst.PaperFaithful.Pearl.TriangleFirstIncidence
#print JainFirst.PaperFaithful.Pearl.TrineMorseParity
#print JainFirst.PaperFaithful.Pearl.TrineCupAtZeroClass
#print JainFirst.PaperFaithful.Pearl.ComparisonData.BoundaryAcceptance
#print JainFirst.PaperFaithful.Pearl.DifferentialMatricesAgree
#print JainFirst.PaperFaithful.Pearl.TriangleAccepted
#print JainFirst.PaperFaithful.Pearl.AntidiagonalAccepted
#print JainFirst.PaperFaithful.Pearl.CountedLocalModels
#print JainFirst.PaperFaithful.Pearl.SourceCountedLocalModels
#print JainFirst.PaperFaithful.Pearl.CliffordUnaryIncidence
#print JainFirst.PaperFaithful.Pearl.BC12IntegralBoundaryCycle
#print JainFirst.PaperFaithful.Pearl.BC12DifferentialAssertion
#print JainFirst.PaperFaithful.Pearl.BC12MinimalStructuralAssertion
#print JainFirst.PaperFaithful.Pearl.BC12MinimalPositivity
#print JainFirst.PaperFaithful.Pearl.BC12CanonicalComparisonAssertion
#print JainFirst.PaperFaithful.Pearl.BuhovskyLeibnizAssertion
#print JainFirst.PaperFaithful.Pearl.BuhovskyFirstPageCupAssertion
#print JainFirst.PaperFaithful.Pearl.graphSourceGeometry
#print JainFirst.PaperFaithful.Pearl.graphSourceCharacter
#print JainFirst.PSS.BoundaryIdentities
#print JainFirst.PSS.BoundaryCompactification
#print JainFirst.PSS.ClassPreservingGluing

set_option pp.universes false

#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.FiniteFibres
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.counts
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.counts_coefficient
#print axioms
  JainFirst.PaperFaithful.Pearl.OperationFamily.exists_configuration_of_coefficient_ne_zero
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.RigidIndex
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.classIndex_of_rigidIndex
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.Broken
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.brokenClass
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.broken_count
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.BrokenBoundaryEven
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.boundaryIdentity_of_brokenBoundaryEven
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.BoundaryRealization
#print axioms
  JainFirst.PaperFaithful.Pearl.OperationFamily.brokenBoundaryEven_of_boundaryRealization
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.boundaryIdentity_of_boundaryRealization
#print axioms JainFirst.PaperFaithful.Pearl.BC12IntegralBoundaryCycle
#print axioms JainFirst.PaperFaithful.Pearl.boundaryCycle_modTwo
#print axioms JainFirst.PaperFaithful.Pearl.TriangleEvaluationFibre
#print axioms JainFirst.PaperFaithful.Pearl.triangleEvaluationClass
#print axioms JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle_eq
#print axioms JainFirst.PaperFaithful.Pearl.triangleEvaluationCycle_common
#print axioms JainFirst.PaperFaithful.Pearl.triangleSweep_pairing
#print axioms JainFirst.PaperFaithful.Pearl.triangle_firstEntry_eq_evaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl.TriangleNullaryRealization
#print axioms JainFirst.PaperFaithful.Pearl.triangleCurvature_of_nullaryRealization
#print axioms JainFirst.PaperFaithful.Pearl.TriangleNullaryEvaluationFibre
#print axioms JainFirst.PaperFaithful.Pearl.triangleNullaryEvaluationClass
#print axioms JainFirst.PaperFaithful.Pearl.TriangleNullaryComparison
#print axioms JainFirst.PaperFaithful.Pearl.triangleCurvature_of_nullaryComparison
#print axioms JainFirst.PaperFaithful.Pearl.TriangleMarkedCycleComparison
#print axioms JainFirst.PaperFaithful.Pearl.TriangleFirstIncidence
#print axioms JainFirst.PaperFaithful.Pearl.triangleFirstDifferential_of_markedIncidence
#print axioms JainFirst.PaperFaithful.Pearl.ZeroExponentSupport
#print axioms JainFirst.PaperFaithful.Pearl.weightedLaurent_coeff_zero
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.PositiveClasses
#print axioms JainFirst.PaperFaithful.Pearl.OperationFamily.zeroExponentSupport_of_positiveClasses
#print axioms JainFirst.PaperFaithful.Pearl.trineCohomologyBasis
#print axioms JainFirst.PaperFaithful.Pearl.exists_trine_degreeOne_ne_zero
#print axioms JainFirst.PaperFaithful.Pearl.TrineMorseParity
#print axioms JainFirst.PaperFaithful.Pearl.TrineCupAtZeroClass
#print axioms JainFirst.PaperFaithful.Pearl.triangleClassicalMorse_of_zeroClass
#print axioms JainFirst.PaperFaithful.Pearl.triangleClassicalCup_of_zeroClass
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.FiniteFibres
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.map
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.map_entry
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.basedMap
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.basedMap_entry
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.entry_eq_of_compactification
#print axioms JainFirst.PaperFaithful.Pearl.DifferentialMatricesAgree
#print axioms JainFirst.PaperFaithful.Pearl.isoOfDifferentialMatrices
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.FiniteFibres
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.forwardMap
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.reverseMap
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.pearlHomotopyMap
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.chordHomotopyMap
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.BoundaryAcceptance
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.homotopyEquiv
#print axioms JainFirst.PaperFaithful.Pearl.ComparisonData.specializedHomotopyEquiv
#print axioms JainFirst.PaperFaithful.Pearl.periodicComparison_of_countedAcceptance
#print axioms JainFirst.PaperFaithful.Pearl.periodicComparison_symm_of_countedAcceptance
#print axioms JainFirst.PaperFaithful.Pearl.cappedClass_weight
#print axioms JainFirst.PaperFaithful.Pearl.classCount_capping
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.recap
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.recap_finite
#print axioms JainFirst.PaperFaithful.Pearl.MapFamily.recap_map_entry
#print axioms JainFirst.PaperFaithful.Pearl.positiveDiscClasses
#print axioms JainFirst.PaperFaithful.Pearl.BC12PositiveCoefficients
#print axioms JainFirst.PaperFaithful.Pearl.BC12ClassCoefficients
#print axioms JainFirst.PaperFaithful.Pearl.BC12DifferentialAssertion
#print axioms JainFirst.PaperFaithful.Pearl.BC12MinimalStructuralAssertion
#print axioms JainFirst.PaperFaithful.Pearl.BC12MinimalPositivity
#print axioms JainFirst.PaperFaithful.Pearl.BC12_characterSpecialization_monomial
#print axioms JainFirst.PaperFaithful.Pearl.BC12CanonicalComparisonAssertion
#print axioms JainFirst.PaperFaithful.Pearl.BuhovskyCoefficients
#print axioms JainFirst.PaperFaithful.Pearl.BuhovskyLeibnizAssertion
#print axioms JainFirst.PaperFaithful.Pearl.BuhovskyFirstPageCupAssertion
#print axioms JainFirst.PaperFaithful.Pearl.criticalHemispherePair_zero
#print axioms JainFirst.PaperFaithful.Pearl.CliffordGenerator
#print axioms JainFirst.PaperFaithful.Pearl.CliffordUnaryIncidence
#print axioms JainFirst.PaperFaithful.Pearl.cliffordDifferential_zero_of_incidence
#print axioms JainFirst.PaperFaithful.Pearl.homologyEquivOfZeroDifferential
#print axioms JainFirst.PaperFaithful.Pearl.cliffordHomologyEquiv_of_incidence
#print axioms JainFirst.PaperFaithful.Pearl.cliffordEven_nonzero_of_incidence
#print axioms JainFirst.PaperFaithful.Pearl.BoundaryData
#print axioms JainFirst.PaperFaithful.Pearl.BoundaryData.Accepted
#print axioms JainFirst.PaperFaithful.Pearl.BoundaryData.boundaryIdentity
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData
#print axioms JainFirst.PaperFaithful.Pearl.triangleDegreeOne
#print axioms JainFirst.PaperFaithful.Pearl.triangleDegreeOne_ne_zero
#print axioms JainFirst.PaperFaithful.Pearl.TriangleAccepted
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.index
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.boundaryIdentity
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.curvature
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.firstDifferential
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.classicalMorse
#print axioms JainFirst.PaperFaithful.Pearl.TriangleData.classicalCup
#print axioms JainFirst.PaperFaithful.Pearl.AntidiagonalData
#print axioms JainFirst.PaperFaithful.Pearl.AntidiagonalAccepted
#print axioms JainFirst.PaperFaithful.Pearl.AntidiagonalData.index
#print axioms JainFirst.PaperFaithful.Pearl.AntidiagonalData.boundaryIdentity
#print axioms JainFirst.PaperFaithful.Pearl.localTrineLift
#print axioms JainFirst.PaperFaithful.Pearl.triangleComplex
#print axioms JainFirst.PaperFaithful.Pearl.antidiagonalComplex
#print axioms JainFirst.PaperFaithful.Pearl.triangle_operations_zero_of_accepted
#print axioms JainFirst.PaperFaithful.Pearl.triangle_even_nonzero_of_accepted
#print axioms JainFirst.PaperFaithful.Pearl.antidiagonal_even_nonzero_of_accepted
#print axioms JainFirst.PaperFaithful.Pearl.localPearlModels_of_countedPSS
#print axioms JainFirst.PaperFaithful.Pearl.sourceSelfNonzero_of_countedLocalPSS
#print axioms JainFirst.PaperFaithful.Pearl.CountedLocalModels
#print axioms JainFirst.PaperFaithful.Pearl.localPearlModels_of_countedLocalModels
#print axioms JainFirst.PaperFaithful.Pearl.graphLocalPearlModels_of_countedLocalModels
#print axioms JainFirst.PaperFaithful.Pearl.graphSourceSelfNonzero_of_countedLocalModels
#print axioms JainFirst.PaperFaithful.Pearl.graphSourceGeometry
#print axioms JainFirst.PaperFaithful.Pearl.graphSourceCharacter
#print axioms JainFirst.PaperFaithful.Pearl.graphSourceCharacter_apply
#print axioms JainFirst.PaperFaithful.Pearl.SourceCountedLocalModels
#print axioms JainFirst.PaperFaithful.Pearl.graphLocalPearlModels_of_sourceCountedLocalModels
