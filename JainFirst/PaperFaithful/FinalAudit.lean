module

public import JainFirst.PaperFaithful.FinalTheorem
public import JainFirst.PaperFaithful.FinalHonesty
public import JainFirst.PaperFaithful.RootNonvacuity
public import JainFirst.PaperFaithful.RootClassRefinement
import all JainFirst.PaperFaithful.FinalComparison
import all JainFirst.PaperFaithful.FinalGeometry
import all JainFirst.PaperFaithful.FinalGraph
import all JainFirst.PaperFaithful.FinalLiterature
import all JainFirst.PaperFaithful.FinalLocal
import all JainFirst.PaperFaithful.FinalNative
import all JainFirst.PaperFaithful.FinalPSS
import all JainFirst.PaperFaithful.FinalSpecial
import all JainFirst.PaperFaithful.FinalTheorem
import all JainFirst.PaperFaithful.FinalHonesty

/-!
# Exact signatures, expanded final premises and axiom receipt for M9e

Every new public proved declaration is checked and axiom-audited below.
The three open premise classes and their lower predicates are printed explicitly.
No source assertion or construction hypothesis is installed as an axiom.
-/

public noncomputable section

set_option pp.universes true
set_option pp.proofs false
set_option format.width 100
set_option maxRecDepth 2048

#check @JainFirst.PaperFaithful.FinalSmithSourceData
#check @JainFirst.PaperFaithful.FinalComparisonData
#check @JainFirst.PaperFaithful.FinalComparisonConstructed
#check @JainFirst.PaperFaithful.FinalComparisonAdaptation
#check @JainFirst.PaperFaithful.FinalSmithCAssertion
#check @JainFirst.PaperFaithful.FinalSpecialAssertion
#check @JainFirst.PaperFaithful.countedComparisonAcceptance_of_final
#check @JainFirst.PaperFaithful.finalIncidencePairing
#check @JainFirst.PaperFaithful.finalIncidencePairing_single
#check @JainFirst.PaperFaithful.FinalGeometryData
#check @JainFirst.PaperFaithful.FinalGeometryConstructed
#check @JainFirst.PaperFaithful.FinalGeometryAdaptation
#check @JainFirst.PaperFaithful.FinalGeometryExistence
#check @JainFirst.PaperFaithful.finalGeometryData
#check @JainFirst.PaperFaithful.finalGeometryData_constructed
#check @JainFirst.PaperFaithful.FinalOrdinaryAdaptation
#check @JainFirst.PaperFaithful.compactifiedConstruction_of_finalGeometry
#check @JainFirst.PaperFaithful.finalInput_nonempty
#check @JainFirst.PaperFaithful.FinalGraphData
#check @JainFirst.PaperFaithful.FinalGraphData.pole
#check @JainFirst.PaperFaithful.FinalGraphData.PT
#check @JainFirst.PaperFaithful.FinalGraphData.torusModel
#check @JainFirst.PaperFaithful.FinalGraphData.localData
#check @JainFirst.PaperFaithful.FinalGraphData.special
#check @JainFirst.PaperFaithful.FinalGraphData.smith
#check @JainFirst.PaperFaithful.FinalGraphData.comparison
#check @JainFirst.PaperFaithful.FinalGraphConstructed
#check @JainFirst.PaperFaithful.finalGraphFinite
#check @JainFirst.PaperFaithful.finalGraph_constructed
#check @JainFirst.PaperFaithful.finalGraph_special_source_fixed
#check @JainFirst.PaperFaithful.finalGraph_smith_source_fixed
#check @JainFirst.PaperFaithful.FinalGraphCited
#check @JainFirst.PaperFaithful.FinalUniversalNormalization
#check @JainFirst.PaperFaithful.FinalGraphAdaptation
#check @JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalGraph
#check @JainFirst.PaperFaithful.specialPearlModule_nontrivial
#check @JainFirst.PaperFaithful.zeroSpecialPearlData
#check @JainFirst.PaperFaithful.zeroSpecialPearl_constructed
#check @JainFirst.PaperFaithful.zeroSpecialPearl_comparisons
#check @JainFirst.PaperFaithful.zeroSpecialPearl_square
#check @JainFirst.PaperFaithful.fixedSpecialSquare_does_not_imply_bijective
#check @JainFirst.PaperFaithful.zeroSpecialPearl_not_sourceAssertion
#check @JainFirst.PaperFaithful.fixedIncidenceComparison_determines_map
#check @JainFirst.PaperFaithful.zero_not_fixedIncidenceComparison
#check @JainFirst.PaperFaithful.fixedSourceSquares_do_not_imply_native_injective
#check @JainFirst.PaperFaithful.finalSourceAssertions_require_actual_naturality
#check @JainFirst.PaperFaithful.FinalBC12Ring
#check @JainFirst.PaperFaithful.FinalTrineIntegralH1
#check @JainFirst.PaperFaithful.FinalLiteratureData
#check @JainFirst.PaperFaithful.FinalBC12Assertions
#check @JainFirst.PaperFaithful.FinalBC12BoundaryAssertions
#check @JainFirst.PaperFaithful.FinalTriangleAdaptation
#check @JainFirst.PaperFaithful.triangleAccepted_of_final
#check @JainFirst.PaperFaithful.FinalLocalData
#check @JainFirst.PaperFaithful.FinalLocalConstructed
#check @JainFirst.PaperFaithful.finalLocalTrineFinite
#check @JainFirst.PaperFaithful.finalLocalEdgeFinite
#check @JainFirst.PaperFaithful.finalLocal_constructed
#check @JainFirst.PaperFaithful.FinalLocalSourceAssertions
#check @JainFirst.PaperFaithful.FinalLocalAdaptation
#check @JainFirst.PaperFaithful.countedLocalModels_of_final
#check @JainFirst.PaperFaithful.FinalNativeAnalysis
#check @JainFirst.PaperFaithful.FinalNativeCoherence
#check @JainFirst.PaperFaithful.FinalPSSData
#check @JainFirst.PaperFaithful.FinalPSSSourceAssertion
#check @JainFirst.PaperFaithful.FinalPSSAdaptation
#check @JainFirst.PaperFaithful.comparisonBoundaryAcceptance_of_finalPSS
#check @JainFirst.PaperFaithful.SpecialPearlModule
#check @JainFirst.PaperFaithful.SpecialPearlData
#check @JainFirst.PaperFaithful.castSpecialPearlTarget
#check @JainFirst.PaperFaithful.castSpecialPearlTarget_phi
#check @JainFirst.PaperFaithful.castSpecialPearlTarget_p
#check @JainFirst.PaperFaithful.specialPearlEndD
#check @JainFirst.PaperFaithful.SpecialPearlConstructed
#check @JainFirst.PaperFaithful.specialPearlEndD_sq
#check @JainFirst.PaperFaithful.SpecialPearlComparisons
#check @JainFirst.PaperFaithful.fixedSpecialMap
#check @JainFirst.PaperFaithful.FixedSpecialSquare
#check @JainFirst.PaperFaithful.SpecialPearlSourceAssertion
#check @JainFirst.PaperFaithful.homologyMap_bijective_of_fixed_inverse
#check @JainFirst.PaperFaithful.unrestrictedSpecialSquare_of_fixed
#check @JainFirst.PaperFaithful.FinalLowerConstructionAt
#check @JainFirst.PaperFaithful.finalSelectedGraph
#check @JainFirst.PaperFaithful.finalSelectedGraph_constructed
#check @JainFirst.PaperFaithful.FinalLowerCitedAt
#check @JainFirst.PaperFaithful.FinalLowerAdaptationAt
#check @JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalSelected
#check @JainFirst.PaperFaithful.FinalLowerConstructionExistence
#check @JainFirst.PaperFaithful.ConstructionExistence
#check @JainFirst.PaperFaithful.finalLiteratureData
#check @JainFirst.PaperFaithful.LiteratureLI01
#check @JainFirst.PaperFaithful.LiteratureLI02
#check @JainFirst.PaperFaithful.LiteratureLI04
#check @JainFirst.PaperFaithful.LiteratureLI06LI07
#check @JainFirst.PaperFaithful.CitedAssertions
#check @JainFirst.PaperFaithful.AdaptationObligations
#check @JainFirst.PaperFaithful.lowerCountedMapAcceptances_of_classes
#check @JainFirst.PaperFaithful.countedAcceptanceConstruction_of_classes
#check @JainFirst.PaperFaithful.jainFirstConjecture_of_paperFaithful
#check @JainFirst.PaperFaithful.finalConstructedOwnFunctorDomain_nonempty

/-- info: 'JainFirst.PaperFaithful.countedComparisonAcceptance_of_final' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.countedComparisonAcceptance_of_final
/-- info: 'JainFirst.PaperFaithful.finalIncidencePairing_single' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalIncidencePairing_single
/-- info: 'JainFirst.PaperFaithful.finalGeometryData_constructed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalGeometryData_constructed
/-- info: 'JainFirst.PaperFaithful.compactifiedConstruction_of_finalGeometry' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.compactifiedConstruction_of_finalGeometry
/-- info: 'JainFirst.PaperFaithful.finalInput_nonempty' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalInput_nonempty
/-- info: 'JainFirst.PaperFaithful.finalGraphFinite' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalGraphFinite
/-- info: 'JainFirst.PaperFaithful.finalGraph_constructed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalGraph_constructed
/-- info: 'JainFirst.PaperFaithful.finalGraph_special_source_fixed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalGraph_special_source_fixed
/-- info: 'JainFirst.PaperFaithful.finalGraph_smith_source_fixed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalGraph_smith_source_fixed
/-- info: 'JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalGraph' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalGraph
/-- info: 'JainFirst.PaperFaithful.specialPearlModule_nontrivial' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.specialPearlModule_nontrivial
/-- info: 'JainFirst.PaperFaithful.zeroSpecialPearl_constructed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.zeroSpecialPearl_constructed
/-- info: 'JainFirst.PaperFaithful.zeroSpecialPearl_comparisons' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.zeroSpecialPearl_comparisons
/-- info: 'JainFirst.PaperFaithful.zeroSpecialPearl_square' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.zeroSpecialPearl_square
/-- info: 'JainFirst.PaperFaithful.fixedSpecialSquare_does_not_imply_bijective' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.fixedSpecialSquare_does_not_imply_bijective
/-- info: 'JainFirst.PaperFaithful.zeroSpecialPearl_not_sourceAssertion' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.zeroSpecialPearl_not_sourceAssertion
/-- info: 'JainFirst.PaperFaithful.fixedIncidenceComparison_determines_map' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.fixedIncidenceComparison_determines_map
/-- info: 'JainFirst.PaperFaithful.zero_not_fixedIncidenceComparison' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.zero_not_fixedIncidenceComparison
/-- info: 'JainFirst.PaperFaithful.fixedSourceSquares_do_not_imply_native_injective' depends on
axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.fixedSourceSquares_do_not_imply_native_injective
/-- info: 'JainFirst.PaperFaithful.finalSourceAssertions_require_actual_naturality' depends on
axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalSourceAssertions_require_actual_naturality
/-- info: 'JainFirst.PaperFaithful.triangleAccepted_of_final' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.triangleAccepted_of_final
/-- info: 'JainFirst.PaperFaithful.finalLocalTrineFinite' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalLocalTrineFinite
/-- info: 'JainFirst.PaperFaithful.finalLocalEdgeFinite' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalLocalEdgeFinite
/-- info: 'JainFirst.PaperFaithful.finalLocal_constructed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalLocal_constructed
/-- info: 'JainFirst.PaperFaithful.countedLocalModels_of_final' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.countedLocalModels_of_final
/-- info: 'JainFirst.PaperFaithful.comparisonBoundaryAcceptance_of_finalPSS' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.comparisonBoundaryAcceptance_of_finalPSS
/-- info: 'JainFirst.PaperFaithful.castSpecialPearlTarget_phi' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.castSpecialPearlTarget_phi
/-- info: 'JainFirst.PaperFaithful.castSpecialPearlTarget_p' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.castSpecialPearlTarget_p
/-- info: 'JainFirst.PaperFaithful.specialPearlEndD_sq' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.specialPearlEndD_sq
/-- info: 'JainFirst.PaperFaithful.homologyMap_bijective_of_fixed_inverse' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.homologyMap_bijective_of_fixed_inverse
/-- info: 'JainFirst.PaperFaithful.unrestrictedSpecialSquare_of_fixed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.unrestrictedSpecialSquare_of_fixed
/-- info: 'JainFirst.PaperFaithful.finalSelectedGraph_constructed' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalSelectedGraph_constructed
/-- info: 'JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalSelected' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.fixedCountedAcceptances_of_finalSelected
/-- info: 'JainFirst.PaperFaithful.lowerCountedMapAcceptances_of_classes' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.lowerCountedMapAcceptances_of_classes
/-- info: 'JainFirst.PaperFaithful.countedAcceptanceConstruction_of_classes' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.countedAcceptanceConstruction_of_classes
/-- info: 'JainFirst.PaperFaithful.jainFirstConjecture_of_paperFaithful' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.jainFirstConjecture_of_paperFaithful
/-- info: 'JainFirst.PaperFaithful.finalConstructedOwnFunctorDomain_nonempty' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finalConstructedOwnFunctorDomain_nonempty

#print JainFirst.PaperFaithful.CitedAssertions
#print JainFirst.PaperFaithful.ConstructionExistence
#print JainFirst.PaperFaithful.AdaptationObligations
#print JainFirst.PaperFaithful.LiteratureLI01
#print JainFirst.PaperFaithful.LiteratureLI02
#print JainFirst.PaperFaithful.LiteratureLI04
#print JainFirst.PaperFaithful.LiteratureLI06LI07
#print JainFirst.PaperFaithful.FinalGeometryConstructed
#print JainFirst.PaperFaithful.FinalGeometryAdaptation
#print JainFirst.PaperFaithful.FinalNativeAnalysis
#print JainFirst.PaperFaithful.FinalNativeCoherence
#print JainFirst.PaperFaithful.FinalLowerConstructionAt
#print JainFirst.PaperFaithful.FinalGraphConstructed
#print JainFirst.PaperFaithful.FinalGraphCited
#print JainFirst.PaperFaithful.FinalGraphAdaptation
#print JainFirst.PaperFaithful.FinalUniversalNormalization
#print JainFirst.PaperFaithful.FinalComparisonConstructed
#print JainFirst.PaperFaithful.FinalComparisonAdaptation
#print JainFirst.PaperFaithful.FinalSmithCAssertion
#print JainFirst.PaperFaithful.FinalSpecialAssertion
#print JainFirst.PaperFaithful.SpecialPearlConstructed
#print JainFirst.PaperFaithful.SpecialPearlComparisons
#print JainFirst.PaperFaithful.FixedSpecialSquare
#print JainFirst.PaperFaithful.SpecialPearlSourceAssertion
#print JainFirst.PaperFaithful.FinalLocalConstructed
#print JainFirst.PaperFaithful.FinalLocalSourceAssertions
#print JainFirst.PaperFaithful.FinalLocalAdaptation
#print JainFirst.PaperFaithful.FinalTriangleAdaptation
#print JainFirst.PaperFaithful.FinalPSSSourceAssertion
#print JainFirst.PaperFaithful.FinalPSSAdaptation
#print JainFirst.PaperFaithful.FinalBC12Assertions
#print JainFirst.PaperFaithful.FinalBC12BoundaryAssertions

#check @JainFirst.PaperFaithful.classesInput_nonempty
/-- info: 'JainFirst.PaperFaithful.classesInput_nonempty' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.classesInput_nonempty
#check @JainFirst.PaperFaithful.exists_trineLazzarini_input
/-- info: 'JainFirst.PaperFaithful.exists_trineLazzarini_input' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.exists_trineLazzarini_input
#check @JainFirst.PaperFaithful.compactifiedGeometry_nativeCountDomain
/-- info: 'JainFirst.PaperFaithful.compactifiedGeometry_nativeCountDomain' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.compactifiedGeometry_nativeCountDomain
#check @JainFirst.PaperFaithful.unrestrictedSpecialSquare_iff_bijective
/-- info: 'JainFirst.PaperFaithful.unrestrictedSpecialSquare_iff_bijective' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.unrestrictedSpecialSquare_iff_bijective
#check @JainFirst.PaperFaithful.no_complex_scalar_specialization
/-- info: 'JainFirst.PaperFaithful.no_complex_scalar_specialization' depends on axioms: [propext,
Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.no_complex_scalar_specialization
#check @JainFirst.PaperFaithful.trine_no_weightedRecovery_on_actualEvaluationCounts
/-- info: 'JainFirst.PaperFaithful.trine_no_weightedRecovery_on_actualEvaluationCounts' depends on
axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.trine_no_weightedRecovery_on_actualEvaluationCounts
#check @JainFirst.PaperFaithful.scalarAction_homology_counterexample
/-- info: 'JainFirst.PaperFaithful.scalarAction_homology_counterexample' depends on axioms:
[propext, Classical.choice.{u}, Quot.sound.{u}]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.scalarAction_homology_counterexample
