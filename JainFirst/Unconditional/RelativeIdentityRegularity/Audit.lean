module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer
public import JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization
public import JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout
public import JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection
public import JainFirst.Unconditional.RelativeIdentityRegularity.SameTube
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption
public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import all JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer
import all JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures
import all JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients
import all JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction
import all JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
import all JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization
import all JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout
import all JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity
import all JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection
import all JainFirst.Unconditional.RelativeIdentityRegularity.SameTube
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry
import all JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption
import all JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization,
    `JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection,
    `JainFirst.Unconditional.RelativeIdentityRegularity.SameTube,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption,
    `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identitySlice_fderiv_eq_certifiedLinearization, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identitySlice_surjective_of_certifiedLinearization, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identitySlice_fderiv_eq_certifiedLinearization_on_shrink, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentitySliceRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedIdentitySliceRegular_of_surjective, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.LevelIdentitySliceRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.levelIdentitySliceRegular_of_levelRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedSection_residual_on_valueBall, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.realizedRestriction_of_certifiedSection, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.actualStripStateRegular_of_certifiedSection, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.LevelRegularInOriginalChart, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.levelRegularInOriginalChart_of_levelRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.allStripsRegular_in_originalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.actualStripStateRegular_of_levelRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_timeDerivative, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_density, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_complexStructure, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_residual, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identityToStrip, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identityToStrip_map, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identityToStrip_toContinuation, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.toContinuation_identityToStrip, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_principal, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_zeroth, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.moving_identity_readout, `JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.moving_identity_stateDerivative, `JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.moving_identity_stateDerivative_surjective, `JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_gauge_frame, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.relative_frame_reference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_certifiedMovingReference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_certifiedIdentityReference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingReadout_smooth, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingCoefficientDomain, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingReadout_eq_tube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingReadout_eq_restrictedTube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingReadout_reference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_movingMap_reference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_radius, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_value, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_tube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_compactTube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_region_subset, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_core_iff, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_map, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_map_zero, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_frame, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_readout_eq, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube_coefficientDomain, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReferenceFiniteReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReferenceSourceClock, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.contDiff_certifiedReferenceFiniteReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.contDiff_certifiedReferenceSourceClock, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_physicalFeature_firstJetBound, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "inductive"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.mk, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "constructor"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_certifiedReferenceReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileIdentitySlices, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.retainedProfileIdentitySlices, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageIdentitySlices, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.selectedStageIdentitySlices, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.select_originalPacket_regularCylindricalMembers_identitySlices, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileRegularInOriginalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.retainedProfileRegularInOriginalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageRegularInOriginalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.selectedStageRegularInOriginalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.select_originalPacket_regularCylindricalMembers_originalCharts, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.sections_eqOn_of_identity_readout, `JainFirst.Unconditional.RelativeIdentityRegularity.SameTube, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.fderiv_eq_of_identity_readout, `JainFirst.Unconditional.RelativeIdentityRegularity.SameTube, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identity_derivative_surjective_on_same_tube, `JainFirst.Unconditional.RelativeIdentityRegularity.SameTube, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedMovingIdentity_stateDerivative, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedMovingIdentity_stateDerivative_surjective, `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.RegularIdentityMovingSection, `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity, "inductive"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.RegularIdentityMovingSection.mk, `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity, "constructor"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_regularIdentityMovingSection, `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentityFaceRegularity, `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.constructedIdentityFaceRegularity_of_surjective, `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentityFaceRegularity, `JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.levelConstructedIdentityFaceRegularity_of_levelRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileConstructedIdentity, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.retainedProfileConstructedIdentity, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageConstructedIdentity, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.selectedStageConstructedIdentity, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.select_originalPacket_regularCylindricalMembers_constructedIdentity, `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contDiff_neckReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckClock, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contDiff_neckClock, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckJet, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contDiff_neckJet, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckArgument, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contDiff_neckArgument, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckJet_eq_actual, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.vertical_neckReadout, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckArgument_mem_domain_iff, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.sphereSlots, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contDiff_sphereSlots, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.spherePoints, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.sphereSlots_inclusion, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.ambientNormalize, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.contMDiffOn_ambientNormalize, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.ambientNormalize_leftInverse, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_identityMovingCoefficients, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.identitySolution_at_relativeParameter, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.exists_identityMovingSection, `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.spatialTube_eq_of_coordinates, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.spatialTube_value_mem_plane, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.relativeMovingTube_eq_reference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_ends, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_sides, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_as_movingReference, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_as_movingReference_planes, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_as_movingReference_tube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_as_movingReference_rawTube, `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.NativeSectionChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "inductive"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.NativeSectionChosen.mk, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "constructor"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.genericChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroNeckChord, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroNeckOrdinaryStrip, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.exists_identityCompatibleChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.exists_startingProfileRegular, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.exists_retainedStageChoice, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.select_retainedStageSection, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.selectedSection_identity_stateDerivative, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.movingRelative_nativeContinuationSection_at_reference, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_movingRelative_nativeContinuationSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_retainedMovingRelative_nativeContinuationSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember_native, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember_identity_regular, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem")]
  unless owners.size == 24 && required.size == 132 do
    throwError "Relative identity implementation/public-head inventory changed (expected 24 origins and 132 public heads)"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentitySliceRegular,
    `JainFirst.Unconditional.RelativeIdentityRegularity.LevelIdentitySliceRegular,
    `JainFirst.Unconditional.RelativeIdentityRegularity.LevelRegularInOriginalChart,
    `JainFirst.Unconditional.RelativeIdentityRegularity.identityToStrip,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedReferenceReadout.restrictedTube,
    `JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReferenceFiniteReadout,
    `JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReferenceSourceClock,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileIdentitySlices,
    `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageIdentitySlices,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileRegularInOriginalCharts,
    `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageRegularInOriginalCharts,
    `JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentityFaceRegularity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentityFaceRegularity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.RetainedProfileConstructedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedStageConstructedIdentity,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckReadout,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckClock,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckJet,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.neckArgument,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.sphereSlots,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.spherePoints,
    `JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients.ambientNormalize,
    `JainFirst.Unconditional.RelativeIdentityRegularity.identitySolution_at_relativeParameter,
    `JainFirst.Unconditional.RelativeIdentityRegularity.certifiedReference_as_movingReference,
    `JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroNeckChord,
    `JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroNeckOrdinaryStrip,
    `JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.select_retainedStageSection,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember]
  unless contractDefinitions.size == 29 do
    throwError "Relative identity expanded-definition inventory changed (expected 29 definitions)"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Relative identity contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate relative-identity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing relative-identity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Relative-identity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Relative-identity owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Relative-identity owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeIdentityRegularity." then
      unless owners.contains imp.module do
        throwError m!"Imported relative-identity source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate relative-identity required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required relative-identity head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative-identity public head: {name}"
    if isPrivateName name then
      throwError m!"Required relative-identity public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required relative-identity head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required relative-identity head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required relative-identity head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required relative-identity head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required relative-identity head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete relative-identity public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"RELATIVE_IDENTITY_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Relative identity contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Relative identity contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete relative identity contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"RELATIVE_IDENTITY_CONTRACT {contractRow.compress}"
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
      throwError m!"Relative-identity actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Relative-identity actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive relative-identity axiom in {name}: {axiomName}"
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
      logInfo m!"RELATIVE_IDENTITY_AXIOMS {row.compress}"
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
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RELATIVE_IDENTITY_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_IDENTITY_TOTAL {summary.compress}"
