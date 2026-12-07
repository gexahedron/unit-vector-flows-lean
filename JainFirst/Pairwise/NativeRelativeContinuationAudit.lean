module

public import JainFirst.Pairwise.NativeRelativeContinuationScale
public import JainFirst.Pairwise.NativeRelativeContinuationPerturbation
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
public import JainFirst.Pairwise.NativeRelativeContinuationCompact
public import JainFirst.Pairwise.NativeRelativeContinuationCompactSelected
public import JainFirst.Pairwise.NativeRelativeContinuationWindows
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Pairwise.NativeRelativeContinuationJets
public import JainFirst.Pairwise.NativeRelativeContinuationMovingClock
public import JainFirst.Pairwise.NativeRelativeContinuationMovingData
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
public import JainFirst.Pairwise.NativeRelativeContinuationDensity
public import JainFirst.Pairwise.NativeRelativeContinuationCompactJets
public import JainFirst.Pairwise.NativeRelativeContinuationMovingConfinement
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingJets
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeSupport
public import JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity
import all JainFirst.Pairwise.NativeRelativeContinuationScale
import all JainFirst.Pairwise.NativeRelativeContinuationPerturbation
import all JainFirst.Pairwise.NativeRelativeContinuationCompactCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompact
import all JainFirst.Pairwise.NativeRelativeContinuationCompactSelected
import all JainFirst.Pairwise.NativeRelativeContinuationWindows
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Pairwise.NativeRelativeContinuationJets
import all JainFirst.Pairwise.NativeRelativeContinuationMovingClock
import all JainFirst.Pairwise.NativeRelativeContinuationMovingData
import all JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import all JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
import all JainFirst.Pairwise.NativeRelativeContinuationDensity
import all JainFirst.Pairwise.NativeRelativeContinuationCompactJets
import all JainFirst.Pairwise.NativeRelativeContinuationMovingConfinement
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
import all JainFirst.Pairwise.NativeRelativeContinuationMovingJets
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeSupport
import all JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity
import Lean

/-!
# Exhaustive origin and recursive axiom audit for relative continuation data

All originating declarations, including private and generated declarations,
are audited. Every explicitly declared public head retains its exact origin,
visibility and declaration kind. Only the standard three Lean axioms are permitted.
This audit checks proof dependencies; it does not assert regularity or compactness.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationScale, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.contDiff_relativeScale, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_nonneg, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_eq_zero_of_nonpos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_pos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_le_exp, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_le_one, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_eq_exp, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.tendsto_relativeScale_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.tendsto_relativeScale_smul_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_smul_surjective, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationPerturbation, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.continuationData_eq_of_coefficients, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_add, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_smul, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_tsupport_subset, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_range, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_complexStructure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_eq_base_of_nonpos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_eq_rescaled_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_hamiltonian_of_outside, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_exactOnStripData, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_residual, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_hamiltonian_difference_tendsto_zero, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactCore, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.AgreesAt, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.AgreesAt.refl, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.AgreesAt.symm, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.AgreesAt.trans, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily, "inductive"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.data, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.data_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.data_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.jointSmooth_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.constant, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.constant_agrees, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.translated, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.translated_agrees, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.freeze_compatible, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.contMDiff_freeze, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blendStructure, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blendStructure_compatible, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blend, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blend_left, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blend_right, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blend_agrees, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompact, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.ofStripData_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.agreesAt_of_exact, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.data_eq_of_agreesAt, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactSplice, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_identity, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_eq_splice, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_forward, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_reverse, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_ends, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_forward_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_reverse_window, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactSelected, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.SmoothFamily.blend_structure_eq, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.compactRoundTrip_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_identity, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_ends, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_forward, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_reverse, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_jointSmooth_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_lower_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_upper_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_forward_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_reverse_window, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationWindows, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_agreesAt_base, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_agreesAt_left_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_agreesAt_right_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_central_hamiltonian_limit, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_uniform_hamiltonian_difference, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_identity, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_ends, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_jointSmooth_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_lower_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_upper_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_forward_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_reverse_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_middle_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_middle_hamiltonian_tendsto, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationJets, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_iteratedFDeriv_difference, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_iteratedFDeriv_difference_tendsto_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativeData_uniform_iteratedFDeriv_difference, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingClock, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.gate, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.gate_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.gate_eq_one, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.gate_mem_Icc, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_gate, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_clock, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_clock_neck, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_mem_Icc, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_left, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_right, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_negative_tail, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_positive_tail, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.clock_totalVariation_le_two, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_uniform_clock_collar_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingData, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftHamiltonian, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftHamiltonian_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.neckPerturbation, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.neckPerturbation_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointSmooth_neckPerturbation, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_sameComplexStructure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.member_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.perturbation_zero_negative, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.perturbation_zero_positive, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_hamiltonian_left, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_hamiltonian_right, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_structure_member, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_exact_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_exact_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_hamiltonian_of_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointSmooth_data_hamiltonian, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingTracks, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_mem_Icc, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_left, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_right, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_compactClock_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile_smooth, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile_jointSmooth, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile_horizontal_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.profile_eq_shear, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerSlice, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_eq_support, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerSlice_isProperMap, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerSlice_isLagrangian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_left, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_right, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_middle, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingSelected, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_sameComplexStructure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_exact_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_lower_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_end_neighborhood_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_exterior_split, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_hamiltonian_outside_target, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_exterior_zero_X, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_left_window, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_right_window, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationDensity, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.structureEquiv, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.structureEquiv_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.structureEquiv_symm_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.directionTransfer, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.directionTransfer_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.directionTransfer_direction, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.transferFrame, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.transferFrame_direction, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.transferFrame_continuousOn, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.dense_directions_at_data, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.frame_direction_bound_at_data, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_dense_directions, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.relativePerturbation_frame_direction_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactJets, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRoundTrip_middle_hamiltonian_germs, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_uniform_middle_jets, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.selectedCompactRelativeData_middle_structure_jets, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingConfinement, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData_uniform_confinement, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingRelative, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedSourceCore, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.isOpen_translatedSourceCore, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedSourceCore_nonempty, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftedParameter, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftedParameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftedParameter_zero_neck, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftedParameter_tendsto, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.shiftedParameter_surjective, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedPerturbation, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_sameComplexStructure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_exact_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_exact_middle, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_eq_perturbHamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_residual, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_left_error, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_right_error, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_left_limit, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_right_limit, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_zero_X_of_perturbations, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingJets, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_left_uniform_jets, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_right_uniform_jets, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack_window_bounds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_selected_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_selected_exterior_split, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_selected_zero_X, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_uniform_confinement, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_free_region_visit, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_one_core_visit, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeSupport, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedClosedSourceCore, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.isCompact_translatedClosedSourceCore, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.neckPerturbation_tsupport_subset, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.neckPerturbation_hasCompactSupport, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedPerturbation_tsupport_subset, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedPerturbation_hasCompactSupport, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_tsupport_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_hasCompactSupport_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedPerturbation_left_range, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedPerturbation_right_range, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity, #[
      (`JainFirst.Pairwise.NativeRelativeContinuation.realProd_add_real, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.stripMap_compactStripShift_complex, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedData, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedData_structure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedData_direction, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.hamiltonianSourceShift, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.shiftHamiltonian_eq_comp, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.shiftHamiltonian_hasCompactSupport, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.shiftHamiltonian_shift_neg, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedOpen, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedFrame, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedFrame_continuousOn, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslatedFrame_direction, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.shiftHamiltonian_localized_support, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslated_dense_directions, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.sourceTranslated_frame_direction_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation_direction, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation_left_range, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation_right_range, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation_dense_directions, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.translatedPerturbation_direction_split, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuation.effectiveTranslatedPerturbation_frame_direction_bound, "theorem")])]
  unless owners.size == 20 do
    throwError "Unexpected relative-continuation origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for (name, requiredKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      let actualKind ← match fullEnv.find? name with
        | some (.thmInfo _) => pure "theorem"
        | some (.defnInfo _) => pure "definition"
        | some (.inductInfo _) => pure "inductive"
        | _ => throwError m!"Unexpected declaration kind for required head: {name}"
      unless actualKind == requiredKind do
        throwError m!"Wrong declaration kind for {name}: {actualKind}, expected {requiredKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_RELATIVE_CONTINUATION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_RELATIVE_CONTINUATION_ORIGIN {summary.compress}"
  unless seenRequired.size == 260 do
    throwError "Unexpected required public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_RELATIVE_CONTINUATION_SUMMARY {summary.compress}"
