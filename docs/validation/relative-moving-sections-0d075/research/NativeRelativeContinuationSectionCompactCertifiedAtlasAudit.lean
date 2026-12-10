module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero
import all JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlas
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlas
import Lean

/-! Exhaustive actual-origin, full-public-type, definition-body and recursive
Std3 audit candidate for the finite compact recovery/atlas and certified
same-linearization union with its direct same-packet native atlas assembly.
All twenty-five origins, ninety-one required public heads and nine
definition bodies are explicit. Private and generated declarations are
enumerated by actual module ownership.

The thirteen recovery/atlas sources, eleven cap/certified/operator
sources and one final certified native atlas are checked together.
No theorem proof-body exception is allowed. This uncompiled audit
grants no compiler, mathematical or paper-action acceptance.

The final certified atlas derives recovery, coverage and a homeomorphism
on the exact newly certified C/P. Older existential presented witnesses
are still not identified with this packet. Original spectral packages
and the all-candidate end-jet supplier remain explicit inputs. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlas]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_core_zero_iff_nativeEquation, `JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_completed_zero_weakEquation, `JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedFixedSphereProductReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedFixedSphereProductReadout.mk, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedFixedSphereProductReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.mk, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.sectionMap, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.linearization, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.nativeSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_with_reference, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_exact_endRays, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationEndJets.compactRelative_ordinary_fullEndJets, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationEndJets.compactRelative_ordinaryFinal_fullEndJets, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationEndJets.compactRelative_cylindricalPhysical_fullEndJets, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationEndJets.compactRelative_cylindricalFinal_fullEndJets, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.FixedSphereProductReadoutGeometry, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.FixedSphereProductReadoutGeometry.mk, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedFixedSphereProductReadout.retainedGeometry, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_at_geometry, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_with_geometry, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment, "theorem"),
    (`JainFirst.Pairwise.CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactReference_joint_neighborhood, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_joint_native_coverage, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.background_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_isWeakCauchyRiemannOn, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_interior, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_closedStrip, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, "theorem"),
    (`JainFirst.Floer.ConfinedContinuationEnergy.exists_continuationDensity_bound_on_compact_of_structure_cap_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, "theorem"),
    (`JainFirst.Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_structure_at_boundedLength, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_finiteEnergy_of_longitudinal_memLp, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.compact_sides, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.memLp_longitudinal_two, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.native_of_completed_zero, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinary_compactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinaryFinal_compactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalPhysical_compactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalFinal_compactPresentedRecovery, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedCorrespondence, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactPresentedRecovery_with_nativeCoverage, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinary_compactPresentedCorrespondence, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinaryFinal_compactPresentedCorrespondence, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalPhysical_compactPresentedCorrespondence, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalFinal_compactPresentedCorrespondence, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_joint_nativeZero_homeomorph_of_value_factorization, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactPresentedCorrespondence_with_nativeAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinary_compactPresentedAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_ordinaryFinal_compactPresentedAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalPhysical_compactPresentedAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_cylindricalFinal_compactPresentedAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.compactContinuationFrozenFeatureAt, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.compactContinuation_fullFeatureJet_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.compactContinuation_background_closed_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.mk, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_certifiedFixedSphereProductReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_with_certifiedGeometry, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.frame_endJet, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.feature_endJet, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.background_endRate, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.end_width_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.CertifiedFixedSphereProductReadout.exists_common_backgroundEnds, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_frozen_cap_slices, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactFrozenReadoutGeometry_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_exactCompactFlowFrameGauge_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_actualCompactFrozenGauge_cancellation_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactEndAttachment_of_actualFrozenReadout_at, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.limit_eq_physicalReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.normalizedEndAttachment_of_physicalReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.stateBackground_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePrincipal, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePotential, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePrincipal_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePotential_readout, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePotential_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_stateCoefficient_bound, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.stateLinearization_ae, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_exactStateOperator, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.stateCoefficient_limit_of_fullBackground, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exactTimeReference, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_actualSignedEndFrame_of_normalizedEnd, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePrincipal_eq_native_on_closedStrip, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.actualTrace_isLagrangian, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.linearization_isFredholm_of_normalizedEnds, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_fredholm, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompactSectionConstruction_nativeAtlas, `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlas, "theorem")]
  let bodyNames : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.sectionMap,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.linearization,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedFixedSphereProductReadout.retainedGeometry,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedRecovery,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedCorrespondence,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.CompactPresentedAtlas,
    `JainFirst.Pairwise.NativeSelectedContinuationFredholm.compactContinuationFrozenFeatureAt,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePrincipal,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.statePotential]
  let instanceProofBodies : Array Name := #[]
  unless owners.size == 25 && required.size == 91 &&
      bodyNames.size == 9 && instanceProofBodies.size == 0 do
    throwError "Compact certified atlas union audit inventory cardinality changed"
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
      throwError m!"Duplicate compact certified atlas union owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing compact certified atlas union owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Compact certified atlas union owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Compact certified atlas union owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Compact certified atlas union owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeRelativeContinuationSection" then
      unless owners.contains imp.module do
        throwError m!"Direct compact certified atlas union import missing from origin inventory: {imp.module}"
  for bodyName in bodyNames do
    unless required.any (fun row ↦ row.1 == bodyName &&
        (row.2.2 == "definition" ||
          (row.2.2 == "theorem" && instanceProofBodies.contains bodyName))) do
      throwError m!"Expanded body is absent from its required declaration inventory: {bodyName}"
  for (name, _, kind) in required do
    if kind == "definition" && !bodyNames.contains name then
      throwError m!"Required definition is absent from body inventory: {name}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate compact certified atlas union public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Compact certified atlas union public head has unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported compact certified atlas union public head: {name}"
    if isPrivateName name then
      throwError m!"Required compact certified atlas union public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Compact certified atlas union public head lacks actual origin: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Compact certified atlas union public head has wrong actual origin: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Compact certified atlas union public head absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Compact certified atlas union declaration kind differs for {name}: {kindOf info}, expected {expectedKind}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Compact certified atlas union public type is open: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Compact certified atlas union public type rendering is incomplete: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COMPACT_CERTIFIED_ATLAS_PUBLIC {row.compress}"
      if bodyNames.contains name then
        let body ← match info with
          | .defnInfo d => pure d.value
          | .thmInfo d =>
            if instanceProofBodies.contains name then pure d.value
            else throwError m!"Unapproved theorem body in compact certified atlas union audit: {name}"
          | _ => throwError m!"Expanded compact certified atlas union head has unsupported kind: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Compact certified atlas union body is open: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
            let opts := opts.setBool `pp.deepTerms true
            let opts := opts.set `pp.maxSteps (1000000 : Nat)
            let opts := opts.setBool `pp.proofs true
            let opts := opts.setBool `pp.funBinderTypes true
            opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Compact certified atlas union body rendering is incomplete: {name}"
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson expectedKind),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"COMPACT_CERTIFIED_ATLAS_BODY {bodyRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Compact certified atlas union origin is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Compact certified atlas union declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive compact certified atlas union axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"COMPACT_CERTIFIED_ATLAS_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_CERTIFIED_ATLAS_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("expanded_bodies", toJson bodyNames.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_CERTIFIED_ATLAS_TOTAL {summary.compress}"
