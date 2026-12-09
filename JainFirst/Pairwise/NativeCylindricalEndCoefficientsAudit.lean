module

import all JainFirst.Pairwise.NativeCylindricalEndAmbientMap
import all JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace
import all JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization
import all JainFirst.Pairwise.NativeCylindricalEndWeightedFibres
import all JainFirst.Pairwise.NativeCylindricalEndWeightedImage
import Lean

/-! Exhaustive origin audit of the actual cylindrical-end coefficient packet.
Private and generated originating declarations are included; only the three
standard logical axioms are permitted. Every frozen public head must retain
its exact implementation-module origin. This audit is unexecuted in the source draft. -/

open Lean Elab Command

#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv_at_edge
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv_away
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_apply
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_symm_apply
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_image_edgeStage_insert
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomotopy
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_zero
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_one
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_away
#check @JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_at_edge
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection_return
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection_degree
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_selectedDegree
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_selectedHalfMaslov
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_rest
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingReturn_away
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport_eq_range
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport_outgoing
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperPair
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_evaluate_false
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_evaluate_true
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndLabels
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndBranes
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees_disc
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees_absolute
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageLabels
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageBranes
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_disc
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_absolute
#check @JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEndFalse_normalizationGauge
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseNormalizationGauge
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseModuli_normalization
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseImageModuli_evaluation
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_inverseExponent
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_weight
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeShift
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalIsolated_totalDegree
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeFibreEquiv
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeFibre_finite_iff
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegree_lowerBound
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairLabels
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairLabels_mapsTo
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairClassMap
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndModuliEvaluation
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePairLabels_mapsTo
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePairClassMap
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageModuliEvaluation
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndBoundaryClock
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndClockedMap
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndClockedMap_mapsTo
#check @JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEndGlobal_endpoint_gauge
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalGauge
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_evaluation
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalIsolated_evaluation
#check @JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_homeomorph_congr
#check @JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEnds_sameDatum_weightedImage

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalEndAmbientMap,
    `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace,
    `JainFirst.Pairwise.NativeCylindricalEndCoefficients,
    `JainFirst.Pairwise.NativeCylindricalEndGraphNormalization,
    `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres,
    `JainFirst.Pairwise.NativeCylindricalEndWeightedImage]
  let required : Array (Name × Name) := #[
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv_at_edge, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorphInv_away, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_apply, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_symm_apply, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomeomorph_image_edgeStage_insert, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomotopy, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_zero, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_one, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_away, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.nativeTraceEdgeEndHomotopy_at_edge, `JainFirst.Pairwise.NativeCylindricalEndAmbientMap),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection_return, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingSphereProjection_degree, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_selectedDegree, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_selectedHalfMaslov, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_outgoing_rest, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndOutgoingReturn_away, `JainFirst.Pairwise.NativeCylindricalEndCoefficientTrace),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport_eq_range, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperSupport_outgoing, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperPair, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_evaluate_false, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndUpperBrane_evaluate_true, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndLabels, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndBranes, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees_disc, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPolygonDegrees_absolute, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageLabels, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageBranes, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_disc, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_absolute, `JainFirst.Pairwise.NativeCylindricalEndCoefficients),
    (`JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEndFalse_normalizationGauge, `JainFirst.Pairwise.NativeCylindricalEndGraphNormalization),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseNormalizationGauge, `JainFirst.Pairwise.NativeCylindricalEndGraphNormalization),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseModuli_normalization, `JainFirst.Pairwise.NativeCylindricalEndGraphNormalization),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndFalseImageModuli_evaluation, `JainFirst.Pairwise.NativeCylindricalEndGraphNormalization),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_inverseExponent, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_weight, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeShift, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalIsolated_totalDegree, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeFibreEquiv, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegreeFibre_finite_iff, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalDegree_lowerBound, `JainFirst.Pairwise.NativeCylindricalEndWeightedFibres),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairLabels, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairLabels_mapsTo, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndPairClassMap, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndModuliEvaluation, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePairLabels_mapsTo, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePairClassMap, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImageModuliEvaluation, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndBoundaryClock, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndClockedMap, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndClockedMap_mapsTo, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEndGlobal_endpoint_gauge, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalGauge, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalModuli_evaluation, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndGlobalIsolated_evaluation, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.nativeTraceEndImagePolygonDegrees_homeomorph_congr, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage),
    (`JainFirst.Pairwise.GraphCoefficients.exists_nativeTraceEnds_sameDatum_weightedImage, `JainFirst.Pairwise.NativeCylindricalEndWeightedImage)]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Missing cylindrical coefficient module: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]! == moduleName) do
      throwError m!"No declarations originating in {moduleName}"
  for (name,expected) in required do
    unless env.contains name do
      throwError m!"Missing public coefficient head: {name}"
    let some idx := env.getModuleIdxFor? name |
      throwError m!"No origin for required coefficient head: {name}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError m!"Wrong module origin for {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"No origin for coefficient declaration: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name",toJson name.toString),
      ("module",toJson origin.toString),
      ("private",toJson (isPrivateName name)),
      ("axioms",toJson (axioms.map Name.toString))]
    logInfo m!"CYLINDRICAL_END_COEFFICIENT_AXIOMS {entry.compress}"
  logInfo m!"Cylindrical-end coefficient audit passed for {names.size} declarations in {modules.size} implementation modules."
