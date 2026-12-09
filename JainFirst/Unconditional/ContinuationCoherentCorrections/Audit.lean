module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Classes
public import JainFirst.Unconditional.ContinuationCoherentCorrections.CoherentFamily
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Finite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Framed
public import JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Main
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton
public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers
public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Paper
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Classes
import all JainFirst.Unconditional.ContinuationCoherentCorrections.CoherentFamily
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Finite
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Framed
import all JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite
import all JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Main
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Newton
import all JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers
import all JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Paper
import all JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite
import all JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite
import all JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity
import Lean

/-!
# Full-source contract and recursive axiom audit

This audit covers all nineteen owned implementation origins, including the
final original-paper constructor and the earlier per-pair adapter. It is a
source-complete audit candidate; creating this file does not grant compiler
acceptance or change the original action's status. GenericAudit remains the
separate audit of the main-compatible core.

Every explicit non-instance theorem, definition, abbreviation and structure
head is required with its actual owner and kernel kind, as are all structure
constructors. All exported actual-origin declarations, including instances and generated
projections, have their complete types printed. All originating declarations,
including private/generated declarations, undergo recursive Std3 checking;
new axioms, unsafe declarations and partial definitions are rejected.

Every explicit non-instance definition/abbreviation has its body printed, including the
original frame/section/inverse readouts, physical phase extension, finite
and paper carriers, and both literal later-threshold restrictions. Structure
contracts are printed through their full constructor types and checked
inductive metadata; structures are not mistaken for definitions.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.CoherentFamily,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Main,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Paper,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FramedNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.CompactNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.compactNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.MovingNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.movingNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Classes, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.exists_original_coherent_family, `JainFirst.Unconditional.ContinuationCoherentCorrections.CoherentFamily, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.phase_surjective_of_ne_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_carried_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuous_carried_zeros, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.HasEquationGauges, `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.compactOriginalFrame_equationGauges, `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.movingOriginalFrame_equationGauges, `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.paperOriginalFrame_equationGauges, `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousPaperOriginalFrames_equationGauges, `JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_positive_common_lower_bound, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_common_upper_bound, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later_correction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_finiteSliceCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedSource, `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FramedSliceInverse, `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FramedSliceInverse.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FramedZeroConclusion, `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_framed_slice_zeros, `JainFirst.Unconditional.ContinuationCoherentCorrections.Framed, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteParameter, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteRay, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteSource, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteTarget, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteSection, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteDerivative, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteInverse, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteRegion, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_finiteFramedCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.inverse_neck_le_threshold, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.frames_start_le_threshold, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.correction_phase_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.correction_original_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.correction_unique_on_phase, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.correctionAt, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.continuous_correctionAt, `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.sourceGauge_inverse_norm_le, `JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_sourceGauge_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_paperCoherentCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_newton_radius, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_exponential_neck, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_uniform_exponential_slice_zeros, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.CompactBreakingIndex, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.compactOriginalFrame, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.compactOriginalFrame_residual, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.MovingBreakingIndex, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.movingOriginalFrame, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.movingOriginalFrame_residual, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_original_correction, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuous_original_corrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.ofFrames, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.ofFrames_frames, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_originalFrameData_corrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PaperNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.paperNewtonConstruction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PaperBreakingIndex, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.paperOriginalFrame, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.paperOriginalFrame_residual, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.AllPaperBreakingIndex, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.selectedPaperOriginalFrames, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_paperFiniteCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_wholePaperCarrierCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.originalNativeC0_of_originalC1, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseExtension, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseExtension_on_ray, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseExtension_surjective, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseGauge, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_physicalPhaseGaugeNeighborhood, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.laterDomain, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.originalInclusion, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.continuous_originalInclusion, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.originalInclusion_neck_ge, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.isOpen_on_laterRay, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.basePoint, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.originalInclusion_basePoint, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.continuous_extendedFunctional, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.extendedFunctional_surjective, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.extendedFunctional_ne_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.exists_continuous_physicalPhase_correctionAt, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.exists_continuous_original_phase_correctionAt, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.later, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.later_threshold, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.later_correctionAt, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.exists_common_physicalPhase_continuity, `JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_pulledSection_withBackground, `JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_gaugePulledSection_regional, `JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_gaugePulledSection_of_original_contract, `JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_gaugePulledSection_at_base, `JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity, "theorem")]
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedNewtonConstruction,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.CompactNewtonConstruction,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.MovingNewtonConstruction,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.HasEquationGauges,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedSource,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedZeroConclusion,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteParameter,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteRay,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteSource,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteTarget,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteSection,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteDerivative,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteInverse,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.framedFiniteRegion,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.correctionAt,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.CompactBreakingIndex,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.compactOriginalFrame,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.MovingBreakingIndex,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.movingOriginalFrame,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData.ofFrames,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperNewtonConstruction,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PaperBreakingIndex,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.paperOriginalFrame,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.AllPaperBreakingIndex,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.selectedPaperOriginalFrames,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseExtension,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.physicalPhaseGauge,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.laterDomain,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.originalInclusion,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.basePoint,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections.later]
  let contractStructures : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FramedSliceInverse,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteFramedCorrections,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalFrameData,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood]
  unless owners.size == 19 && required.size == 101 &&
      contractDefinitions.size == 32 && contractStructures.size == 5 do
    throwError "Continuation correction full-source inventory changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate continuation correction implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation correction implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation correction owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation correction owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation correction owner lacks required public heads: {owner}"
  for owner in fullEnv.header.moduleNames do
    if owner.toString.startsWith "JainFirst.Unconditional.ContinuationCoherentCorrections." then
      unless owners.contains owner do
        throwError m!"Transitive owned source missing from origin inventory: {owner}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation correction required head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation correction head has an unknown owner: {name}"
    if expectedKind == "definition" then
      unless contractDefinitions.contains name do
        throwError m!"Required continuation correction definition has no body inventory entry: {name}"
    if expectedKind == "inductive" then
      unless contractStructures.contains name do
        throwError m!"Required continuation correction structure has no contract inventory entry: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation correction public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation correction public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation correction head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation correction head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation correction head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation correction head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation correction head has an open elaborated type: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("type_fingerprint", toJson ((hash info.type).toNat))]
      logInfo m!"CONTINUATION_CORRECTIONS_REQUIRED {row.compress}"
  let mut seenContractDefinitions : Array Name := #[]
  for name in contractDefinitions do
    if seenContractDefinitions.contains name then
      throwError m!"Duplicate continuation correction contract definition: {name}"
    seenContractDefinitions := seenContractDefinitions.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "definition") do
      throwError m!"Contract definition missing from required public inventory: {name}"
    let some (.defnInfo declaration) := fullEnv.find? name
      | throwError m!"Contract head is not a definition: {name}"
    if declaration.value.hasMVar || declaration.value.hasFVar ||
        declaration.value.hasLooseBVars then
      throwError m!"Continuation correction contract has an open body: {name}"
    let renderedBody ← liftTermElabM do
      withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
    if renderedBody.contains '⋯' then
      throwError m!"Incomplete continuation correction contract body rendering: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Contract definition has no actual owner: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson fullEnv.header.moduleNames[idx.toNat]!.toString),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)]
    logInfo m!"CONTINUATION_CORRECTIONS_CONTRACT {row.compress}"
  let mut seenContractStructures : Array Name := #[]
  for name in contractStructures do
    if seenContractStructures.contains name then
      throwError m!"Duplicate continuation correction contract structure: {name}"
    seenContractStructures := seenContractStructures.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "inductive") do
      throwError m!"Structure contract missing from required public inventory: {name}"
    let some (.inductInfo declaration) := fullEnv.find? name
      | throwError m!"Structure contract head is not inductive: {name}"
    unless declaration.ctors.length == 1 do
      throwError m!"Continuation correction structure constructor inventory changed: {name}"
    for ctor in declaration.ctors do
      unless required.any (fun row ↦ row.1 == ctor && row.2.2 == "constructor") do
        throwError m!"Structure constructor is missing from complete-type inventory: {ctor}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("parameters", toJson declaration.numParams),
      ("indices", toJson declaration.numIndices),
      ("constructors", toJson (declaration.ctors.map Name.toString)),
      ("type_fingerprint", toJson ((hash declaration.type).toNat))]
    logInfo m!"CONTINUATION_CORRECTIONS_STRUCTURE {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut printedPublic : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation correction actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation correction actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation correction declaration: {name}"
      if kindOf info == "axiom" then
        throwError m!"New originating continuation correction axiom: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Actual-origin continuation correction type is open: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation correction axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      if publicEnv.contains name then
        let renderedType ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr info.type).pretty (width := 1000000)
        if renderedType.contains '⋯' then
          throwError m!"Incomplete exported continuation correction type rendering: {name}"
        printedPublic := printedPublic.push name
        let publicRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("required_public", toJson (seenRequired.contains name)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("type", toJson renderedType)]
        logInfo m!"CONTINUATION_CORRECTIONS_PUBLIC {publicRow.compress}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_CORRECTIONS_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("printed_public_types", toJson ((names.filter printedPublic.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_CORRECTIONS_ORIGIN {summary.compress}"
  for name in seenRequired do
    unless printedPublic.contains name do
      throwError m!"Required public head has no complete exported type: {name}"
  unless printedPublic.size == (allNames.filter publicEnv.contains).size do
    throwError "Not every exported actual-origin declaration received a full type"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("printed_public_types", toJson printedPublic.size),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("contract_definitions", toJson contractDefinitions.size),
    ("contract_structures", toJson contractStructures.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_CORRECTIONS_TOTAL {summary.compress}"
