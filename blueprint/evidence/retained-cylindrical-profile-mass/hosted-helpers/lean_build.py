#!/usr/bin/env python3
"""Private-output Lean closure builder; never mutates shared source roots."""
import argparse, concurrent.futures, fcntl, hashlib, json, os, pathlib, re, subprocess, sys, time

# CI-only port: preserve local logical paths, but never execute on the shared host.
if (os.environ.get('GITHUB_ACTIONS') != 'true' or
        os.environ.get('RUNNER_ENVIRONMENT') != 'github-hosted' or
        os.environ.get('RUNNER_OS') != 'Linux' or
        os.environ.get('GITHUB_REPOSITORY') != 'gexahedron/unit-vector-flows-lean' or
        os.environ.get('GITHUB_EVENT_NAME') != 'pull_request' or
        os.environ.get('GITHUB_HEAD_REF') != 'codex/profile-mass-verification-20261206-606cb5' or
        os.environ.get('GITHUB_BASE_REF') != 'codex/base-conservation-verification-20261206-33b22'):
    raise RuntimeError('Only the dedicated isolated GitHub-hosted CI job may run this port')

BASE = pathlib.Path('/workspace/scratch/33b22a72589c')
REPO = BASE / 'unit-vector-flows-lean'
SHARED = pathlib.Path('/workspace/scratch/5fb2342231f8/unit-vector-flows-lean')
BOUNDARY_BASE = pathlib.Path('/workspace/scratch/cbf0fcea624f')
RIGID_BASE = pathlib.Path('/workspace/scratch/e351f6a4b9b5')
TOOLCHAIN = pathlib.Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
LEAN = TOOLCHAIN / 'bin/lean'
PACKAGES = [p['name'] for p in json.loads((REPO/'lake-manifest.json').read_text())['packages']]
ROOTS = [REPO] + [REPO/'.lake/packages'/p for p in PACKAGES]
BUILDROOTS = [p/'.lake/build/lib/lean' for p in ROOTS]
SHARED_BUILDS = []  # CI owns verified external artifacts; no peer paths are read.
BUILTIN = TOOLCHAIN/'lib/lean'
LOGS = BASE/'build/logs'
RECEIPTS = BASE/'build/receipts'
REUSED = BASE/'build/reused'
for p in BUILDROOTS + [LOGS, RECEIPTS, REUSED]: p.mkdir(parents=True, exist_ok=True)
PRIVATE_OUTPUT_ROOTS=tuple(set([BASE.resolve()]+BUILDROOTS+[p.resolve() for p in BUILDROOTS]))
ENV = os.environ.copy()
ENV['PATH'] = str(TOOLCHAIN/'bin') + os.pathsep + ENV['PATH']
ENV['LEAN_PATH'] = os.pathsep.join(str(p) for p in BUILDROOTS+SHARED_BUILDS)
ENV['LEAN_SRC_PATH'] = os.pathsep.join(str(p) for p in ROOTS)
ENV['MATHLIB_CACHE_DIR'] = str(BASE/'build/mathlib-cache')
CONFIGS = [REPO/p for p in ['lean-toolchain','lake-manifest.json','lakefile.toml']]
SOURCE_REPLAY_POLICY = BASE/'build/transitive-source-replay-policy.json'
SOURCE_REPLAY_SCHEMA = 'recursive-source-dag-sha256-v1'
_SOURCE_REPLAY_NODES = {}
_SOURCE_REPLAY_AFFECTED = set()

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
COMPILER_SHA=sha(LEAN)
# This exact owned set is forced fresh by run_validation.py on every job.
# Its common budget is precautionary: not every owned root failed at 4096 MiB.
# Binding the literal set to the source spec preserves inherited cache recipes.
OWNED_ROOT_RESOURCE_MODULES=frozenset({
    'JainFirst.Pairwise.NativeCylindricalProfileMass',
    'JainFirst.Pairwise.NativeCylindricalProfileMassWeights',
    'JainFirst.Pairwise.NativeCylindricalProfileMassAudit',
    'JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional',
    'JainFirst.Pairwise.NativeCylindricalProfileMassSelected',
    'JainFirst.Pairwise.NativeCylindricalProfileMassSelectedAudit',
})
# Observed expensive compilations run without a second private worker.
# NativeCylindricalOriginalEndSplitData hit Lean memory_exception at 4096 MiB
# in run47651980138; its next invocation is explicitly isolated at10000 MiB.
# Eleven additional inherited cases already failed4096/passed10000 in base
# run47634734963. Exact source/receipt/log evidence is in resource-evidence.json.
# These fifteen observed inherited cases are distinct from the six owned roots.
# Three further CobordismFixedBoundary dependencies hit the same limit in
# run47654496793; their next invocations are explicitly isolated at10000 MiB.
# Run47655793850 exposed three more stable inherited4096MiB failures.
# The exact981 still-unbuilt inherited modules now receive a precautionary
# isolated10000MiB budget:3 observed failures and978 unbuilt cases.
# Every2034 already-valid project receipt retains its exact original recipe.
# The fixed names and source hashes are bound in resource-evidence.json.
# This changes resources only; no automatic retry or proof-check change.
# Each receipt records the memory cap used by its exact compiler command.
ISOLATED_MODULES={
    'JainFirst.DiscRotatingFredholm',
    'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
    'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
    'JainFirst.Floer.CompactControlledEmbeddedRetracts',
    'JainFirst.Floer.CompactControlledSquareHomotopy',
    'JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass',
    'JainFirst.Floer.ConfinedFiniteStripSewnClass',
    'JainFirst.Floer.ContinuationFamilies',
    'JainFirst.Floer.FiniteStripPathSewing',
    'JainFirst.Floer.FiniteStripPhysicalSewnClass',
    'JainFirst.Floer.FiniteStripSelectedMass',
    'JainFirst.Floer.FiniteStripSewnClass',
    'JainFirst.Floer.GraphDiscEndpointTransportAmbient',
    'JainFirst.Floer.GraphStageDiscEnergy',
    'JainFirst.Floer.GraphStageDiscGeometry',
    'JainFirst.Floer.GraphStageDiscSupport',
    'JainFirst.Floer.HamiltonianBreakNeckCloseness',
    'JainFirst.Floer.HamiltonianBreakPhysicalCuts',
    'JainFirst.Floer.HamiltonianStationaryClass',
    'JainFirst.Floer.NativeStripEmptySelected',
    'JainFirst.Floer.NativeStripFiniteNeckCloseness',
    'JainFirst.Floer.NativeStripFiniteNeckEnergy',
    'JainFirst.Floer.NativeStripFiniteSelectedConservation',
    'JainFirst.Floer.NativeStripSelectedBreak',
    'JainFirst.Floer.NativeStripSelectedConservation',
    'JainFirst.Floer.NativeStripSelectedNecks',
    'JainFirst.Floer.RoundTrineDiscEndpointAcceptance',
    'JainFirst.Floer.SignedSquareHomotopy',
    'JainFirst.Floer.SplitProductClasses',
    'JainFirst.Floer.SplitProductIsolatedFactors',
    'JainFirst.Floer.StripBreakClassConservation',
    'JainFirst.Floer.StripBreakCutClass',
    'JainFirst.Floer.StripSelectedBodyEnergy',
    'JainFirst.Floer.V4.PairExistence.ChordAmbientJetDecay',
    'JainFirst.Floer.V4.PairExistence.ChordEndInitialFrameChoice',
    'JainFirst.Floer.V4.PairExistence.ChordFlowLocalExactness',
    'JainFirst.Floer.V4.PairExistence.ChordFlowTailC1',
    'JainFirst.Floer.V4.PairExistence.FiniteFrozenCollars',
    'JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan',
    'JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison',
    'JainFirst.Floer.V4.PairExistence.NativeStripComparison',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFreeRegularRegions',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFrozenStructure',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeHilbertPair',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFamilyCoefficients',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialParameterDerivative',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart',
    'JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompactification',
    'JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTube',
    'JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests',
    'JainFirst.Floer.V4.PairExistence.SpatialSpliceFixedInverse',
    'JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames',
    'JainFirst.Floer.V4.PairExistence.SpatialStripCompanionSurjectivity',
    'JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex',
    'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
    'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
    'JainFirst.HamiltonianDiscFirstBubble',
    'JainFirst.HamiltonianFirstBubble',
    'JainFirst.HamiltonianSphereFirstBubble',
    'JainFirst.LabelledSquareMaslovReference',
    'JainFirst.Native.BlockC2Area',
    'JainFirst.Native.BlockC2Bubbles',
    'JainFirst.Native.BlockC2ClassArea',
    'JainFirst.Native.BlockC2LowerArea',
    'JainFirst.Native.BlockC2StripGap',
    'JainFirst.Native.BlockC2UpperArea',
    'JainFirst.Native.BlockClosedDeterminantMaslov',
    'JainFirst.Native.BlockComplexRotation',
    'JainFirst.Native.BlockComplexTangentRegrouping',
    'JainFirst.Native.BlockDeterminantMaslov',
    'JainFirst.Native.BlockF2CompactPerturbation',
    'JainFirst.Native.BlockF2CornerParametrix',
    'JainFirst.Native.BlockF2CornerStripInverse',
    'JainFirst.Native.BlockF2EndCornerPatch',
    'JainFirst.Native.BlockF2EndDefectBounds',
    'JainFirst.Native.BlockF2FibreCutoff',
    'JainFirst.Native.BlockF2FibreFieldDefect',
    'JainFirst.Native.BlockF2FibrePartition',
    'JainFirst.Native.BlockF2PairedPrincipalBounds',
    'JainFirst.Native.BlockF2PairedPrincipalFrame',
    'JainFirst.Native.BlockF2WithinCutoff',
    'JainFirst.Native.BlockF3AreaRestrictions',
    'JainFirst.Native.BlockF3BundleExp',
    'JainFirst.Native.BlockF3Maslov',
    'JainFirst.Native.BlockG2Classes',
    'JainFirst.Native.BlockG2Translation',
    'JainFirst.Native.BlockGDiscCoordinates',
    'JainFirst.Native.BlockGPointwise',
    'JainFirst.Native.BlockLabelledDeterminant',
    'JainFirst.Native.BlockLowerComplexTangentRotation',
    'JainFirst.Native.BlockLowerDeterminantMaslov',
    'JainFirst.Native.BlockLowerDeterminantRestriction',
    'JainFirst.Native.BlockLowerHemisphereCoordinates',
    'JainFirst.Native.BlockTangentDeterminant',
    'JainFirst.Native.BlockUpperDeterminantMaslov',
    'JainFirst.Native.BlockUpperDeterminantRestriction',
    'JainFirst.Native.CompactCompanionWindow',
    'JainFirst.Native.CompactDiscTrineRange',
    'JainFirst.Native.NativeAmbientCompanionDerivative',
    'JainFirst.Native.NativeKleinHilbertDerivative',
    'JainFirst.Native.NativeKleinHilbertWeighted',
    'JainFirst.Native.NativeRelativeAmbientAction',
    'JainFirst.Native.SliceCornerBubbles',
    'JainFirst.Native.SliceTorusBubbles',
    'JainFirst.Native.SliceTorusWeights',
    'JainFirst.Native.SpatialRelativeWeakEquation',
    'JainFirst.Native.StripAmbientUniversalDetection',
    'JainFirst.Native.StripAnalysis.AmbientStripJetDifference',
    'JainFirst.Native.StripAnalysis.AmbientWeightedTopology',
    'JainFirst.Native.StripAnalysis.CayleyPrincipalIndex',
    'JainFirst.Native.StripAnalysis.CayleyStripIndex',
    'JainFirst.Native.StripAnalysis.DifferenceDecay',
    'JainFirst.Native.StripAnalysis.FrameTransport',
    'JainFirst.Native.StripAnalysis.GeometricTailFrame',
    'JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow',
    'JainFirst.Native.StripAnalysis.RelativeCompanionComplexWindow',
    'JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity',
    'JainFirst.Native.StripAnalysis.RelativeSardSmalePullback',
    'JainFirst.Native.StripAnalysis.SquareIntegrable',
    'JainFirst.Native.StripAnalysis.StripBinaryProductCarrier',
    'JainFirst.Native.StripAnalysis.StripBoundaryFrameCompactification',
    'JainFirst.Native.StripAnalysis.StripBoundarySignParity',
    'JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol',
    'JainFirst.Native.StripAnalysis.StripDirectionalParametrix',
    'JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex',
    'JainFirst.Native.StripAnalysis.StripEuclideanPlateauIndex',
    'JainFirst.Native.StripAnalysis.StripExteriorSpliceWeight',
    'JainFirst.Native.StripAnalysis.StripFibreSpliceOperator',
    'JainFirst.Native.StripAnalysis.StripFiniteFibreSplice',
    'JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice',
    'JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison',
    'JainFirst.Native.StripAnalysis.StripJetParameter',
    'JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds',
    'JainFirst.Native.StripAnalysis.StripRecoveryVelocityBounds',
    'JainFirst.Native.StripAnalysis.StripSmoothWeightSplice',
    'JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds',
    'JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant',
    'JainFirst.Native.StripAnalysis.StripThreePieceCutoffs',
    'JainFirst.Native.StripAnalysis.StripThreePieceDefect',
    'JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps',
    'JainFirst.Native.StripAnalysis.StripUnitaryBoundaryPairing',
    'JainFirst.Native.StripAnalysis.StripUnitaryRealFrames',
    'JainFirst.Native.StripAnalysis.TailFrame',
    'JainFirst.Native.StripAnalysis.WeightedComplexTests',
    'JainFirst.Native.StripAnalysis.WeightedJetDerivative',
    'JainFirst.Native.StripCenterRegularNeighborhood',
    'JainFirst.Native.StripChartShiftFamily',
    'JainFirst.Native.StripCompanionSeparation',
    'JainFirst.Native.StripCompanionUniversalDetection',
    'JainFirst.Native.StripForwardPhaseSlice',
    'JainFirst.Native.StripLocalPhaseQuotient',
    'JainFirst.Native.StripPerturbationWindow',
    'JainFirst.Native.StripPhaseChartAssembly',
    'JainFirst.Native.StripQuotientChartAssembly',
    'JainFirst.Native.StripReversalClass',
    'JainFirst.Native.StripReversalFixedEnds',
    'JainFirst.Native.StripReversalIndexEnergy',
    'JainFirst.Native.StripReversalIsolated',
    'JainFirst.Native.WeightedAmbientHilbertAction',
    'JainFirst.NativeInterface.V2.StripSectionChartRelative',
    'JainFirst.NativeInterface.V2.StripSectionChartRestriction',
    'JainFirst.NativeStripAnalyticEnergyGap',
    'JainFirst.NativeStripBoundedCutEnergy',
    'JainFirst.NativeStripExteriorCuts',
    'JainFirst.NativeStripNeckAtChord',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualCoreRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation',
    'JainFirst.Pairwise.CobordismFixedBoundaryAffineCentreResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryAmbientDifferenceDecay',
    'JainFirst.Pairwise.CobordismFixedBoundaryAmbientJetRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseUniqueness',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreMixedJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol',
    'JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonEndJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactAmbientCompanion',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactHomotopy',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCountableRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndEnergy',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyFiniteEndRate',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyFramedEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteTubeWindow',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteVariation',
    'JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm',
    'JainFirst.Pairwise.CobordismFixedBoundaryGlobalCoefficients',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertAmbientDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointFromRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointSectionAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalFromRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertWeightedAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryIncomingPlanarAngleCaps',
    'JainFirst.Pairwise.CobordismFixedBoundaryIncomingTraceFactor',
    'JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeCompression',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeCoreRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeEndResidualTransport',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeProjection',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeStripReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEndInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeWeightedRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointLocalRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRealization',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRecoveredRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection',
    'JainFirst.Pairwise.CobordismFixedBoundaryOrderedEndRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalCentreComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalResidualTransport',
    'JainFirst.Pairwise.CobordismFixedBoundaryProductTracePlanes',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredJetNorm',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRealizedRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRegularityLabels',
    'JainFirst.Pairwise.CobordismFixedBoundaryResidualTangent',
    'JainFirst.Pairwise.CobordismFixedBoundaryRestrictedJointRealization',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactReadoutAttachment',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryReweightSection',
    'JainFirst.Pairwise.CobordismFixedBoundarySameEndRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundarySameFibreResidualProduct',
    'JainFirst.Pairwise.CobordismFixedBoundarySameFibreSymbol',
    'JainFirst.Pairwise.CobordismFixedBoundarySmoothAmbientAction',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedVariation',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal',
    'JainFirst.Pairwise.CobordismFixedBoundaryTraceSliceInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryTubeInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice',
    'JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedIndex',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedSideTangent',
    'JainFirst.Pairwise.ContinuationChartCaps',
    'JainFirst.Pairwise.ContinuationFullWindowArea',
    'JainFirst.Pairwise.ContinuationNativeCappedClass',
    'JainFirst.Pairwise.ContinuationNativeClassArea',
    'JainFirst.Pairwise.ContinuationNativeClassBoundary',
    'JainFirst.Pairwise.ContinuationNativeLabelledClass',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachment',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper',
    'JainFirst.Pairwise.CylindricalGraphFredholm',
    'JainFirst.Pairwise.CylindricalGraphFredholmEnds',
    'JainFirst.Pairwise.CylindricalGraphFredholmTangents',
    'JainFirst.Pairwise.CylindricalGraphFredholmTransversality',
    'JainFirst.Pairwise.CylindricalGraphFredholmWeight',
    'JainFirst.Pairwise.DiscreteLaurentCounts',
    'JainFirst.Pairwise.GraphStageDiscDegrees',
    'JainFirst.Pairwise.GraphStageNativeMaslov',
    'JainFirst.Pairwise.GraphVertexNativeMaslov',
    'JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness',
    'JainFirst.Pairwise.HamiltonianImageContinuationCurvature',
    'JainFirst.Pairwise.HamiltonianImageContinuationEndWindows',
    'JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip',
    'JainFirst.Pairwise.HamiltonianImageContinuationVariation',
    'JainFirst.Pairwise.InvolutiveScalarCounts',
    'JainFirst.Pairwise.LaurentCoefficientUnits',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase',
    'JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound',
    'JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase',
    'JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections',
    'JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex',
    'JainFirst.Pairwise.MixedStageCompatibleAxisSpan',
    'JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles',
    'JainFirst.Pairwise.MixedStageCompatibleCoreFredholm',
    'JainFirst.Pairwise.MixedStageCompatibleCoreMap',
    'JainFirst.Pairwise.MixedStageCompatibleCoreNativeChartTransition',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTrace',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationFrameField',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationTransitionBounds',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCompactPrincipal',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialEndFrame',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialZerothEnd',
    'JainFirst.Pairwise.MixedStageCompatibleCoreTranslationAmbientJets',
    'JainFirst.Pairwise.MixedStageStageMaslovDegree',
    'JainFirst.Pairwise.MixedStageVertexMaslovDegree',
    'JainFirst.Pairwise.NativeBaseStageOriginalPacket',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleFamily',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleReadback',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleRegion',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleVisits',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily',
    'JainFirst.Pairwise.NativeCylindricalAlignedChords',
    'JainFirst.Pairwise.NativeCylindricalAlignedCongruence',
    'JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry',
    'JainFirst.Pairwise.NativeCylindricalAlignedFamily',
    'JainFirst.Pairwise.NativeCylindricalAlignedReadback',
    'JainFirst.Pairwise.NativeCylindricalAlignedSeed',
    'JainFirst.Pairwise.NativeCylindricalAlignedWindow',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharacters',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper',
    'JainFirst.Pairwise.NativeCylindricalBrokenClasses',
    'JainFirst.Pairwise.NativeCylindricalBrokenNecks',
    'JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration',
    'JainFirst.Pairwise.NativeCylindricalBrokenRetained',
    'JainFirst.Pairwise.NativeCylindricalBrokenWeights',
    'JainFirst.Pairwise.NativeCylindricalCommonWeightPicker',
    'JainFirst.Pairwise.NativeCylindricalEndAmbientMap',
    'JainFirst.Pairwise.NativeCylindricalFactorContracts',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinates',
    'JainFirst.Pairwise.NativeCylindricalFactorDiscArea',
    'JainFirst.Pairwise.NativeCylindricalFactorLower',
    'JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemaining',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingArea',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding',
    'JainFirst.Pairwise.NativeCylindricalFactorTransport',
    'JainFirst.Pairwise.NativeCylindricalFactorTrine',
    'JainFirst.Pairwise.NativeCylindricalGraphFiniteChords',
    'JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight',
    'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
    'JainFirst.Pairwise.NativeCylindricalJointCapAssembly',
    'JainFirst.Pairwise.NativeCylindricalMemberCapAssembly',
    'JainFirst.Pairwise.NativeCylindricalMemberRateTransport',
    'JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData',
    'JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer',
    'JainFirst.Pairwise.NativeCylindricalRetainedSpectralWeight',
    'JainFirst.Pairwise.NativeCylindricalRigidNecks',
    'JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity',
    'JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity',
    'JainFirst.Pairwise.NativeGraphCylinder',
    'JainFirst.Pairwise.NativeGraphImageCoefficients',
    'JainFirst.Pairwise.NativeHeightCompletedReversal',
    'JainFirst.Pairwise.NativeHeightCompletedSwap',
    'JainFirst.Pairwise.NativeHeightDegreeSupport',
    'JainFirst.Pairwise.NativeHeightFiniteLaurentCount',
    'JainFirst.Pairwise.NativeHeightFiniteSymmetry',
    'JainFirst.Pairwise.NativeHeightFiniteVertex',
    'JainFirst.Pairwise.NativeImageCylinderCoefficients',
    'JainFirst.Pairwise.NativeStageCommonTorusDeterminantData',
    'JainFirst.Pairwise.NativeStageCommonTorusGaussRange',
    'JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison',
    'JainFirst.Pairwise.NativeTorusDegreeArea',
    'JainFirst.Pairwise.NativeVertexAntipodalCharacter',
    'JainFirst.Pairwise.NativeVertexAntipodalDegrees',
    'JainFirst.Pairwise.NativeVertexCompletedCharacter',
    'JainFirst.Pairwise.NativeVertexDegreeArea',
    'JainFirst.Pairwise.NativeVertexLaurentCount',
    'JainFirst.Pairwise.NativeVertexSwapDegrees',
    'JainFirst.Pairwise.NativeVertexSwapIntegerDegrees',
    'JainFirst.Pairwise.OrdinaryStageBaseEndApplication',
    'JainFirst.Pairwise.OrdinaryStageBaseEndBlockGap',
    'JainFirst.Pairwise.OrdinaryStageBaseEndFrame',
    'JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate',
    'JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral',
    'JainFirst.Pairwise.SemilinearVertexCancellation',
    'JainFirst.Pairwise.StripComparisonRegularPoints',
    'JainFirst.Pairwise.TrineBoundaryFrameSigns',
    'JainFirst.Pairwise.TrineBoundaryRotationFrames',
    'JainFirst.Pairwise.TrineConcentrationBudget',
    'JainFirst.Pairwise.TrineConcentrationBudgetFinite',
    'JainFirst.Pairwise.TrineConcentrationBudgetInterior',
    'JainFirst.Pairwise.TrineContinuationClassArea',
    'JainFirst.Pairwise.TrineEquatorDiscArea',
    'JainFirst.Pairwise.TrineFirstBubbleEnergy',
    'JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite',
    'JainFirst.Pairwise.TrineHeightChainEnergy',
    'JainFirst.Pairwise.TrineHeightChainIndex',
    'JainFirst.Pairwise.TrineHeightClosedChainIndex',
    'JainFirst.Pairwise.TrineHeightCoherentIndexPhase',
    'JainFirst.Pairwise.TrineHeightCrossCircleFinite',
    'JainFirst.Pairwise.TrineHeightCrossCircleSymmetry',
    'JainFirst.Pairwise.TrineHeightDecayAcceptance',
    'JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy',
    'JainFirst.Pairwise.TrineHeightEnergyGap',
    'JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy',
    'JainFirst.Pairwise.TrineHeightFamilyParity',
    'JainFirst.Pairwise.TrineHeightFamilyParityAcceptance',
    'JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance',
    'JainFirst.Pairwise.TrineHeightGluingClass',
    'JainFirst.Pairwise.TrineHeightGluingClassNative',
    'JainFirst.Pairwise.TrineHeightGluingCompactNeck',
    'JainFirst.Pairwise.TrineHeightGluingComponents',
    'JainFirst.Pairwise.TrineHeightGluingConvergence',
    'JainFirst.Pairwise.TrineHeightGluingCorrectedFamily',
    'JainFirst.Pairwise.TrineHeightGluingCorrection',
    'JainFirst.Pairwise.TrineHeightGluingFiniteClass',
    'JainFirst.Pairwise.TrineHeightGluingFiniteFamily',
    'JainFirst.Pairwise.TrineHeightGluingFiniteRegular',
    'JainFirst.Pairwise.TrineHeightGluingFixedWeight',
    'JainFirst.Pairwise.TrineHeightGluingHomotopy',
    'JainFirst.Pairwise.TrineHeightGluingInverse',
    'JainFirst.Pairwise.TrineHeightGluingInverseCoefficients',
    'JainFirst.Pairwise.TrineHeightGluingInverseOperators',
    'JainFirst.Pairwise.TrineHeightGluingIsolated',
    'JainFirst.Pairwise.TrineHeightGluingIsolatedPair',
    'JainFirst.Pairwise.TrineHeightGluingLocalModels',
    'JainFirst.Pairwise.TrineHeightGluingMiddle',
    'JainFirst.Pairwise.TrineHeightGluingNativeCurve',
    'JainFirst.Pairwise.TrineHeightGluingNativeFinite',
    'JainFirst.Pairwise.TrineHeightGluingNativeIndex',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearBackground',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearData',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearNeck',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearNewton',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearTube',
    'JainFirst.Pairwise.TrineHeightGluingNonstationary',
    'JainFirst.Pairwise.TrineHeightGluingOffset',
    'JainFirst.Pairwise.TrineHeightGluingOffsetData',
    'JainFirst.Pairwise.TrineHeightGluingOffsetResidual',
    'JainFirst.Pairwise.TrineHeightGluingOffsetUniform',
    'JainFirst.Pairwise.TrineHeightGluingParameterBackground',
    'JainFirst.Pairwise.TrineHeightGluingParameterOffset',
    'JainFirst.Pairwise.TrineHeightGluingParameterReadout',
    'JainFirst.Pairwise.TrineHeightGluingPatchTube',
    'JainFirst.Pairwise.TrineHeightGluingProperness',
    'JainFirst.Pairwise.TrineHeightGluingPropernessFinite',
    'JainFirst.Pairwise.TrineHeightGluingRegular',
    'JainFirst.Pairwise.TrineHeightGluingSeparation',
    'JainFirst.Pairwise.TrineHeightGluingSmoothOffset',
    'JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground',
    'JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout',
    'JainFirst.Pairwise.TrineHeightGluingSpliceTube',
    'JainFirst.Pairwise.TrineHeightGluingSplicedCentral',
    'JainFirst.Pairwise.TrineHeightGluingSplicedFinite',
    'JainFirst.Pairwise.TrineHeightGluingSplicedProfiles',
    'JainFirst.Pairwise.TrineHeightGluingSplicedSource',
    'JainFirst.Pairwise.TrineHeightGluingStationary',
    'JainFirst.Pairwise.TrineHeightGluingTails',
    'JainFirst.Pairwise.TrineHeightIndexOneCompactness',
    'JainFirst.Pairwise.TrineHeightIndexOneConcentration',
    'JainFirst.Pairwise.TrineHeightIndexOneConvergence',
    'JainFirst.Pairwise.TrineHeightIndexOneFiniteness',
    'JainFirst.Pairwise.TrineHeightIndexOneIsolation',
    'JainFirst.Pairwise.TrineHeightIsolatedEnergy',
    'JainFirst.Pairwise.TrineHeightIsolatedSymmetries',
    'JainFirst.Pairwise.TrineHeightLowEnergyConvergence',
    'JainFirst.Pairwise.TrineHeightLowEnergyProfiles',
    'JainFirst.Pairwise.TrineHeightOffCenterEnergy',
    'JainFirst.Pairwise.TrineHeightOrientation',
    'JainFirst.Pairwise.TrineHeightParityAcceptance',
    'JainFirst.Pairwise.TrineHeightRegularIndexPositive',
    'JainFirst.Pairwise.TrineHeightRelativeChainIndex',
    'JainFirst.Pairwise.TrineHeightSelectedBubbleFree',
    'JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget',
    'JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain',
    'JainFirst.Pairwise.TrineHeightSelectedConservation',
    'JainFirst.Pairwise.TrineHeightSelectedEndpoints',
    'JainFirst.Pairwise.TrineHeightSelectedIndexPhase',
    'JainFirst.Pairwise.TrineHeightSelectedNonempty',
    'JainFirst.Pairwise.TrineHeightSelectedProfileIndices',
    'JainFirst.Pairwise.TrineHeightSelectedProfiles',
    'JainFirst.Pairwise.TrineHeightSignedIndexAdditivity',
    'JainFirst.Pairwise.TrineHeightSingleSelectedConvergence',
    'JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness',
    'JainFirst.Pairwise.TrineHeightStationaryLocal',
    'JainFirst.Pairwise.TrineHeightStationaryRegularity',
    'JainFirst.Pairwise.TrineHeightStationaryTube',
    'JainFirst.Pairwise.TrineHeightStationaryWeight',
    'JainFirst.Pairwise.TrineHeightSubdiscCompactness',
    'JainFirst.Pairwise.TrineHeightTailC1',
    'JainFirst.Pairwise.TrineHeightWeightedCarrier',
    'JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite',
    'JainFirst.Pairwise.TrineHeightWholeFibreFinite',
    'JainFirst.Pairwise.TrineKleinFreeness',
    'JainFirst.Pairwise.TrineKleinHilbertActionSupport',
    'JainFirst.Pairwise.TrineKleinHilbertAmbientAction',
    'JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity',
    'JainFirst.Pairwise.TrineKleinHilbertDerivative',
    'JainFirst.Pairwise.TrineKleinHilbertFamily',
    'JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite',
    'JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection',
    'JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter',
    'JainFirst.Pairwise.TrineKleinHilbertHeightNativeCurve',
    'JainFirst.Pairwise.TrineKleinHilbertHeightNativeGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance',
    'JainFirst.Pairwise.TrineKleinHilbertHeightParity',
    'JainFirst.Pairwise.TrineKleinHilbertHeightRegularData',
    'JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection',
    'JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightStationary',
    'JainFirst.Pairwise.TrineKleinHilbertHeightSubdiscFinite',
    'JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite',
    'JainFirst.Pairwise.TrineKleinHilbertJointCenter',
    'JainFirst.Pairwise.TrineKleinHilbertPhysicalSection',
    'JainFirst.Pairwise.TrineKleinHilbertSpatialSection',
    'JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter',
    'JainFirst.Pairwise.TrineKleinParameterDerivative',
    'JainFirst.Pairwise.TrineKleinPerturbationWindow',
    'JainFirst.Pairwise.TrineNativeAreaPeriods',
    'JainFirst.Pairwise.TrineNativeAreaRestrictions',
    'JainFirst.Pairwise.TrineNativeCompanionFreeRegion',
    'JainFirst.Pairwise.TrineNativeCompanionSeparation',
    'JainFirst.Pairwise.TrineNativeDeterminantMaslov',
    'JainFirst.Pairwise.TrineNativeSignedBlockClass',
    'JainFirst.Pairwise.TrineNativeThomChainClass',
    'JainFirst.Pairwise.TrineNormalizedEndComplexFrame',
    'JainFirst.Pairwise.TrinePhysicalWeightedCarrier',
    'JainFirst.Pairwise.TrineRelativeChordStratum',
    'JainFirst.Pairwise.TrineRelativeJointCenter',
    'JainFirst.Pairwise.TrineRelativeRegularSelection',
    'JainFirst.Pairwise.TrineSpatialAveragedKernel',
    'JainFirst.Pairwise.TrineSpatialAveragedPhase',
    'JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients',
    'JainFirst.Pairwise.TrineSpatialBoundaryWeakChart',
    'JainFirst.Pairwise.TrineSpatialCappedPhase',
    'JainFirst.Pairwise.TrineSpatialCappedPhaseClass',
    'JainFirst.Pairwise.TrineSpatialCappedPhaseIndex',
    'JainFirst.Pairwise.TrineSpatialCenteredRegularity',
    'JainFirst.Pairwise.TrineSpatialChordDeterminantSection',
    'JainFirst.Pairwise.TrineSpatialChordEndNormalization',
    'JainFirst.Pairwise.TrineSpatialClosedChainThom',
    'JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry',
    'JainFirst.Pairwise.TrineSpatialCoherentCappedPhase',
    'JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle',
    'JainFirst.Pairwise.TrineSpatialCompatiblePrincipal',
    'JainFirst.Pairwise.TrineSpatialFeatureL2',
    'JainFirst.Pairwise.TrineSpatialFredholmCenter',
    'JainFirst.Pairwise.TrineSpatialFrozenWindow',
    'JainFirst.Pairwise.TrineSpatialGeometricChainWinding',
    'JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence',
    'JainFirst.Pairwise.TrineSpatialGeometricIndexData',
    'JainFirst.Pairwise.TrineSpatialGluingClass',
    'JainFirst.Pairwise.TrineSpatialGluingClassClocks',
    'JainFirst.Pairwise.TrineSpatialGluingCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorActual',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorModels',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorNonlinear',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorReadback',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorTails',
    'JainFirst.Pairwise.TrineSpatialGluingConvergence',
    'JainFirst.Pairwise.TrineSpatialGluingDirectional',
    'JainFirst.Pairwise.TrineSpatialGluingFibreRadius',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeight',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators',
    'JainFirst.Pairwise.TrineSpatialGluingInverse',
    'JainFirst.Pairwise.TrineSpatialGluingNativeCurve',
    'JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndex',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexPhase',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice',
    'JainFirst.Pairwise.TrineSpatialGluingNeckControl',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearEquation',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearReadout',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearTails',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole',
    'JainFirst.Pairwise.TrineSpatialGluingOffsetReadout',
    'JainFirst.Pairwise.TrineSpatialGluingParameterBackground',
    'JainFirst.Pairwise.TrineSpatialGluingParameterCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingParameterJets',
    'JainFirst.Pairwise.TrineSpatialGluingParameterOffset',
    'JainFirst.Pairwise.TrineSpatialGluingParameterReadout',
    'JainFirst.Pairwise.TrineSpatialGluingPatchActual',
    'JainFirst.Pairwise.TrineSpatialGluingPatchBounds',
    'JainFirst.Pairwise.TrineSpatialGluingPatchFeatures',
    'JainFirst.Pairwise.TrineSpatialGluingPatchMaps',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGauge',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeActual',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeNeighborhood',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource',
    'JainFirst.Pairwise.TrineSpatialGluingProperness',
    'JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient',
    'JainFirst.Pairwise.TrineSpatialGluingReadout',
    'JainFirst.Pairwise.TrineSpatialGluingReadoutEnds',
    'JainFirst.Pairwise.TrineSpatialGluingRegular',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothInverse',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedCentral',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedProjection',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryComparison',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryCovariance',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryFeatures',
    'JainFirst.Pairwise.TrineSpatialGluingTrace',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjection',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated',
    'JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity',
    'JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex',
    'JainFirst.Pairwise.TrineSpatialHeightCommonWeight',
    'JainFirst.Pairwise.TrineSpatialHeightDeterminantReadout',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyIndex',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyWeight',
    'JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames',
    'JainFirst.Pairwise.TrineSpatialHeightTranslationPhase',
    'JainFirst.Pairwise.TrineSpatialIndexActualPair',
    'JainFirst.Pairwise.TrineSpatialIndexAxisGram',
    'JainFirst.Pairwise.TrineSpatialIndexBoundaryFrames',
    'JainFirst.Pairwise.TrineSpatialIndexFredholm',
    'JainFirst.Pairwise.TrineSpatialIndexFromProjections',
    'JainFirst.Pairwise.TrineSpatialIndexHeightNativePair',
    'JainFirst.Pairwise.TrineSpatialIndexLimitInvertibility',
    'JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry',
    'JainFirst.Pairwise.TrineSpatialIndexModelGaugePair',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionDecay',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionFrames',
    'JainFirst.Pairwise.TrineSpatialIndexRelative',
    'JainFirst.Pairwise.TrineSpatialIndexTraceFeatureTails',
    'JainFirst.Pairwise.TrineSpatialIsolatedIndex',
    'JainFirst.Pairwise.TrineSpatialMaslovBoundary',
    'JainFirst.Pairwise.TrineSpatialMaslovCommonFrames',
    'JainFirst.Pairwise.TrineSpatialMaslovCompatibleGauge',
    'JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy',
    'JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames',
    'JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout',
    'JainFirst.Pairwise.TrineSpatialMaslovRoundFrame',
    'JainFirst.Pairwise.TrineSpatialMaslovRoundPrincipal',
    'JainFirst.Pairwise.TrineSpatialMaslovWinding',
    'JainFirst.Pairwise.TrineSpatialNativeAmbientJets',
    'JainFirst.Pairwise.TrineSpatialNativeLocalCoverage',
    'JainFirst.Pairwise.TrineSpatialNativeOpenCharts',
    'JainFirst.Pairwise.TrineSpatialNativeOpenImage',
    'JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart',
    'JainFirst.Pairwise.TrineSpatialNativePhaseSlice',
    'JainFirst.Pairwise.TrineSpatialNativeReadoutTopology',
    'JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart',
    'JainFirst.Pairwise.TrineSpatialNativeRecovery',
    'JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity',
    'JainFirst.Pairwise.TrineSpatialNativeShiftDerivative',
    'JainFirst.Pairwise.TrineSpatialNativeShiftOrbit',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationDecay',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationField',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationKernel',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationTrace',
    'JainFirst.Pairwise.TrineSpatialNativeZeroCriterion',
    'JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding',
    'JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood',
    'JainFirst.Pairwise.TrineSpatialNativeZeroTopology',
    'JainFirst.Pairwise.TrineSpatialNormalizedComplexFrame',
    'JainFirst.Pairwise.TrineSpatialNormalizedEndReadout',
    'JainFirst.Pairwise.TrineSpatialPointPhase',
    'JainFirst.Pairwise.TrineSpatialPrescribedEndFactors',
    'JainFirst.Pairwise.TrineSpatialRelativeChainThom',
    'JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry',
    'JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase',
    'JainFirst.Pairwise.TrineSpatialRoundPhasePrism',
    'JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes',
    'JainFirst.Pairwise.TrineSpatialSectionHeightFredholm',
    'JainFirst.Pairwise.TrineSpatialSectionHeightGauge',
    'JainFirst.Pairwise.TrineSpatialUniformRelativeIndex',
    'JainFirst.Pairwise.TrineSpatialWeightedReadout',
    'JainFirst.Pairwise.TrineSpatialZeroBoundary',
    'JainFirst.Pairwise.TrineSpatialZeroEnergy',
    'JainFirst.Pairwise.TrineSpatialZeroRegularity',
    'JainFirst.Pairwise.TrineSpatialZeroRepresentation',
    'JainFirst.Pairwise.TrineSpatialZeroStrip',
    'JainFirst.PaperFaithful.Pearl.CappedSquareMaps',
    'JainFirst.PaperFaithful.Pearl.CappedSquareSource',
    'JainFirst.PaperFaithful.Pearl.MixedHalfSquareCaps',
    'JainFirst.PaperFaithful.Pearl.ProjectedCappedClassNaturality',
    'JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass',
    'JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap',
    'JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping',
    'JainFirst.PaperFaithful.Pearl.SelfChordCappedClassNaturality',
    'JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoTameBounds',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart',
    'JainFirst.PinchedStripHomotopySource',
    'JainFirst.PolygonFredholmSlice',
    'JainFirst.StripBubble4Blowup',
    'JainFirst.StripBubbleSphereWitness',
    'JainFirst.StripChartContinuation',
    'JainFirst.StripCompactnessClass',
    'JainFirst.StripIntrinsicCoefficients',
    'JainFirst.StripIntrinsicContinuation',
    'JainFirst.StripPrismNative',
    'JainFirst.StripPrismRelativeArea',
    'JainFirst.StripPrismSubdivision',
    'JainFirst.StripTwoEndLocalAction',
    'JainFirst.TiltedTorusNaturality',
    'JainFirst.Topology.LocalSliceOpenEmbedding',
    'JainFirst.TrineSphereRestriction',
    'JainFirst.Unconditional.ContinuationData.Interfaces',
    'JainFirst.Unconditional.ContinuationData.PerturbationCore',
    'JainFirst.Unconditional.ContinuationData.ScalarHilbert',
    'JainFirst.Unconditional.ContinuationWeight.CylindricalAllEnds',
    'JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral',
    'JainFirst.Unconditional.ContinuationWeight.Interfaces',
    'JainFirst.Unconditional.ContinuationWeight.Main',
    'JainFirst.Unconditional.ContinuationWeight.OrdinaryAllStages',
    'JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates',
    'JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.Basic',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryPuncture',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval',
    'JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps',
    'JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction',
    'JainFirst.Unconditional.CrossBlock.Compactness.CompactMass',
    'JainFirst.Unconditional.CrossBlock.Compactness.Concentration',
    'JainFirst.Unconditional.CrossBlock.Compactness.Cylinder',
    'JainFirst.Unconditional.CrossBlock.Compactness.DensityBound',
    'JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.Interfaces',
    'JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalBubble',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalSphere',
    'JainFirst.Unconditional.CrossBlock.Compactness.MassClosed',
    'JainFirst.Unconditional.CrossBlock.Compactness.NeckMatching',
    'JainFirst.Unconditional.CrossBlock.Compactness.Necks',
    'JainFirst.Unconditional.CrossBlock.Compactness.PlaneGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.PlaneLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.PrincipalLevel',
    'JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts',
    'JainFirst.Unconditional.CrossBlock.Compactness.SelectedProfiles',
    'JainFirst.Unconditional.CrossBlock.Compactness.SliceWidth',
    'JainFirst.Unconditional.CrossBlock.Compactness.SphereRemoval',
    'JainFirst.Unconditional.CrossBlock.Compactness.StripFillings',
    'JainFirst.Unconditional.CrossBlock.CrossIncoming',
    'JainFirst.Unconditional.CrossBlock.Energy.ChainIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.ChordAngles',
    'JainFirst.Unconditional.CrossBlock.Energy.ChordSquare',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorReduction',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorReductionFinal',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorWinding',
    'JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps',
    'JainFirst.Unconditional.CrossBlock.Energy.LowerFactor',
    'JainFirst.Unconditional.CrossBlock.Energy.PairArea',
    'JainFirst.Unconditional.CrossBlock.Energy.PairAreaDisc',
    'JainFirst.Unconditional.CrossBlock.Energy.PairMonotoneDiscs',
    'JainFirst.Unconditional.CrossBlock.Energy.PairReduction',
    'JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.ProductPairSlices',
    'JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndexCore',
    'JainFirst.Unconditional.CrossBlock.Energy.Selection',
    'JainFirst.Unconditional.CrossBlock.Energy.SliceCore',
    'JainFirst.Unconditional.CrossBlock.Energy.StripIndexFormula',
    'JainFirst.Unconditional.CrossBlock.Energy.UpperFactor',
    'JainFirst.Unconditional.CrossBlock.Energy.UpperSliceGeneration',
    'JainFirst.Unconditional.CrossBlock.Exclusion',
    'JainFirst.Unconditional.CrossBlock.Interface',
    'JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostLower',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostUpper',
    'JainFirst.Unconditional.CrossBlock.Mass.Budget',
    'JainFirst.Unconditional.CrossBlock.Mass.EnergyConstancy',
    'JainFirst.Unconditional.CrossBlock.Mass.Literal',
    'JainFirst.Unconditional.CrossBlock.Mass.Reduction',
    'JainFirst.Unconditional.CrossBlock.MatchedChain',
    'JainFirst.Unconditional.CrossBlock.TotalIndex',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Chords',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Construction',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm',
    'JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections',
    'JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Frozen',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Protection',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Readback',
    'JainFirst.Unconditional.CylindricalEndData.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Diffeomorph',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.FalseSeed',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Structures',
    'JainFirst.Unconditional.CylindricalEndData.Collars',
    'JainFirst.Unconditional.CylindricalEndData.Construction',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Main',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Neighbourhood',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Adapter',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AmbientAction',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AtVisit',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.JointCenters',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.Section',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.DatumJets',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Main',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Realized',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.Stratum',
    'JainFirst.Unconditional.CylindricalEndData.FirstLemmas',
    'JainFirst.Unconditional.CylindricalEndData.Gaps.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Gaps.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.AmbientAction',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.FinalFrameFamily',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.JointCentres',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.UniversalAt',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.WeightedAt',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Embeddings',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Generic',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Frame',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.ChartTransport',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Image',
    'JainFirst.Unconditional.CylindricalEndData.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Main',
    'JainFirst.Unconditional.CylindricalEndData.Members',
    'JainFirst.Unconditional.CylindricalEndData.Selection.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Selection.Main',
    'JainFirst.Unconditional.CylindricalFredholm.FamilySections',
    'JainFirst.Unconditional.CylindricalFredholm.FamilyStripFamilies',
    'JainFirst.Unconditional.CylindricalFredholm.Main',
    'JainFirst.Unconditional.CylindricalFredholm.Statements',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Cross',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Stationary',
    'JainFirst.Unconditional.CylindricalRegularity.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Bridge',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.PointwiseDerivative',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.SelectionTube',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Transfer',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeResidual',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Atlas',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Classification',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.JointSection',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Companion',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Symbol',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.SymbolFrame',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.EndStrip',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Fibre',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Generic',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Seed',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Packages',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Conjugation',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Reduction',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.SameFibreSplit',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.TracePlanes',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Coordinates',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.FlowBound',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.ModelChange',
    'JainFirst.Unconditional.CylindricalRegularity.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.ConstantModel',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.Family',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.Realization',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction',
    'JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts',
    'JainFirst.Unconditional.OrdinaryStage.ChordFiniteness',
    'JainFirst.Unconditional.OrdinaryStage.Interfaces',
    'JainFirst.Unconditional.OrdinaryStage.RoundBoundary',
    'JainFirst.Unconditional.OrdinaryStage.Selection',
    'JainFirst.Unconditional.Polygon.Index.AmbientMaslov',
    'JainFirst.Unconditional.Polygon.Index.GraphMaslov',
    'JainFirst.Unconditional.Polygon.Index.TorusMaslov',
    'JainFirst.Unconditional.SelectedEndJets.Interfaces',
    'JainFirst.Unconditional.SelectedEndJets.Main',
    'JainFirst.Unconditional.SelectedSection.Interfaces',
    'JainFirst.Unconditional.SelectedSection.Main',
    'JainFirst.Unconditional.SelectedSection.Planes',
    'JainFirst.Unconditional.SelectedWeight.ConsumerFit',
    'JainFirst.Unconditional.SelectedWeight.EndDecay',
    'JainFirst.Unconditional.SelectedWeight.Interfaces',
    'JainFirst.Unconditional.SelectedWeight.Main',
    'JainFirst.Unconditional.SelectedWeight.Spectral',
    'JainFirst.Unconditional.StagePerturbation.Collars',
    'JainFirst.Unconditional.StagePerturbation.ConsumerFit',
    'JainFirst.Unconditional.StagePerturbation.Family',
    'JainFirst.Unconditional.StagePerturbation.Interfaces',
    'JainFirst.Unconditional.StagePerturbation.Main',
    'JainFirst.Unconditional.StagePerturbation.Visits',
    'JainFirst.Unconditional.StageRegularity.Centers.JointCenters',
    'JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred',
    'JainFirst.Unconditional.StageRegularity.Frame.RelativeFrameJetIdentity',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialAmbientJetBound',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialCoordinateJets',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameChange',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameJetBound',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameTrace',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialOffCentre',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate',
    'JainFirst.Unconditional.StageRegularity.Interfaces',
    'JainFirst.Unconditional.StageRegularity.Joint.Coefficients',
    'JainFirst.Unconditional.StageRegularity.Joint.ParameterDerivative',
    'JainFirst.Unconditional.StageRegularity.Joint.Partials',
    'JainFirst.Unconditional.StageRegularity.Joint.Section',
    'JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace',
    'JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage',
    'JainFirst.Unconditional.StageRegularity.Readout.WeightedReadout',
    'JainFirst.Unconditional.StageRegularity.Residual.Carrier',
    'JainFirst.Unconditional.StageRegularity.Universal.AmbientAction',
    'JainFirst.Unconditional.StageRegularity.Universal.AtVisit',
    'JainFirst.Unconditional.StageRegularity.Universal.JointOnto',
} | OWNED_ROOT_RESOURCE_MODULES

def module_memory_mib(module):
    if module in OWNED_ROOT_RESOURCE_MODULES:return 10000
    if module in {
    'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
    'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
    'JainFirst.Floer.CompactControlledEmbeddedRetracts',
    'JainFirst.Floer.CompactControlledSquareHomotopy',
    'JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass',
    'JainFirst.Floer.ConfinedFiniteStripSewnClass',
    'JainFirst.Floer.ContinuationFamilies',
    'JainFirst.Floer.FiniteStripPathSewing',
    'JainFirst.Floer.FiniteStripPhysicalSewnClass',
    'JainFirst.Floer.FiniteStripSelectedMass',
    'JainFirst.Floer.FiniteStripSewnClass',
    'JainFirst.Floer.GraphDiscEndpointTransportAmbient',
    'JainFirst.Floer.GraphStageDiscEnergy',
    'JainFirst.Floer.GraphStageDiscGeometry',
    'JainFirst.Floer.GraphStageDiscSupport',
    'JainFirst.Floer.HamiltonianBreakNeckCloseness',
    'JainFirst.Floer.HamiltonianBreakPhysicalCuts',
    'JainFirst.Floer.HamiltonianStationaryClass',
    'JainFirst.Floer.NativeStripEmptySelected',
    'JainFirst.Floer.NativeStripFiniteNeckCloseness',
    'JainFirst.Floer.NativeStripFiniteNeckEnergy',
    'JainFirst.Floer.NativeStripFiniteSelectedConservation',
    'JainFirst.Floer.NativeStripSelectedBreak',
    'JainFirst.Floer.NativeStripSelectedConservation',
    'JainFirst.Floer.NativeStripSelectedNecks',
    'JainFirst.Floer.RoundTrineDiscEndpointAcceptance',
    'JainFirst.Floer.SignedSquareHomotopy',
    'JainFirst.Floer.SplitProductClasses',
    'JainFirst.Floer.SplitProductIsolatedFactors',
    'JainFirst.Floer.StripBreakClassConservation',
    'JainFirst.Floer.StripBreakCutClass',
    'JainFirst.Floer.StripSelectedBodyEnergy',
    'JainFirst.Floer.V4.PairExistence.ChordAmbientJetDecay',
    'JainFirst.Floer.V4.PairExistence.ChordEndInitialFrameChoice',
    'JainFirst.Floer.V4.PairExistence.ChordFlowLocalExactness',
    'JainFirst.Floer.V4.PairExistence.ChordFlowTailC1',
    'JainFirst.Floer.V4.PairExistence.FiniteFrozenCollars',
    'JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan',
    'JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison',
    'JainFirst.Floer.V4.PairExistence.NativeStripComparison',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFreeRegularRegions',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars',
    'JainFirst.Floer.V4.PairExistence.RoundGraphFrozenStructure',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeHilbertPair',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection',
    'JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFamilyCoefficients',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialParameterDerivative',
    'JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart',
    'JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompactification',
    'JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTube',
    'JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests',
    'JainFirst.Floer.V4.PairExistence.SpatialSpliceFixedInverse',
    'JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames',
    'JainFirst.Floer.V4.PairExistence.SpatialStripCompanionSurjectivity',
    'JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex',
    'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
    'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
    'JainFirst.HamiltonianDiscFirstBubble',
    'JainFirst.HamiltonianFirstBubble',
    'JainFirst.HamiltonianSphereFirstBubble',
    'JainFirst.LabelledSquareMaslovReference',
    'JainFirst.Native.BlockC2Area',
    'JainFirst.Native.BlockC2Bubbles',
    'JainFirst.Native.BlockC2ClassArea',
    'JainFirst.Native.BlockC2LowerArea',
    'JainFirst.Native.BlockC2StripGap',
    'JainFirst.Native.BlockC2UpperArea',
    'JainFirst.Native.BlockClosedDeterminantMaslov',
    'JainFirst.Native.BlockComplexRotation',
    'JainFirst.Native.BlockComplexTangentRegrouping',
    'JainFirst.Native.BlockDeterminantMaslov',
    'JainFirst.Native.BlockF2CompactPerturbation',
    'JainFirst.Native.BlockF2CornerParametrix',
    'JainFirst.Native.BlockF2CornerStripInverse',
    'JainFirst.Native.BlockF2EndCornerPatch',
    'JainFirst.Native.BlockF2EndDefectBounds',
    'JainFirst.Native.BlockF2FibreCutoff',
    'JainFirst.Native.BlockF2FibreFieldDefect',
    'JainFirst.Native.BlockF2FibrePartition',
    'JainFirst.Native.BlockF2PairedPrincipalBounds',
    'JainFirst.Native.BlockF2PairedPrincipalFrame',
    'JainFirst.Native.BlockF2WithinCutoff',
    'JainFirst.Native.BlockF3AreaRestrictions',
    'JainFirst.Native.BlockF3BundleExp',
    'JainFirst.Native.BlockF3Maslov',
    'JainFirst.Native.BlockG2Classes',
    'JainFirst.Native.BlockG2Translation',
    'JainFirst.Native.BlockGDiscCoordinates',
    'JainFirst.Native.BlockGPointwise',
    'JainFirst.Native.BlockLabelledDeterminant',
    'JainFirst.Native.BlockLowerComplexTangentRotation',
    'JainFirst.Native.BlockLowerDeterminantMaslov',
    'JainFirst.Native.BlockLowerDeterminantRestriction',
    'JainFirst.Native.BlockLowerHemisphereCoordinates',
    'JainFirst.Native.BlockTangentDeterminant',
    'JainFirst.Native.BlockUpperDeterminantMaslov',
    'JainFirst.Native.BlockUpperDeterminantRestriction',
    'JainFirst.Native.CompactCompanionWindow',
    'JainFirst.Native.CompactDiscTrineRange',
    'JainFirst.Native.NativeAmbientCompanionDerivative',
    'JainFirst.Native.NativeKleinHilbertDerivative',
    'JainFirst.Native.NativeKleinHilbertWeighted',
    'JainFirst.Native.NativeRelativeAmbientAction',
    'JainFirst.Native.SliceCornerBubbles',
    'JainFirst.Native.SliceTorusBubbles',
    'JainFirst.Native.SliceTorusWeights',
    'JainFirst.Native.SpatialRelativeWeakEquation',
    'JainFirst.Native.StripAmbientUniversalDetection',
    'JainFirst.Native.StripAnalysis.AmbientStripJetDifference',
    'JainFirst.Native.StripAnalysis.AmbientWeightedTopology',
    'JainFirst.Native.StripAnalysis.CayleyPrincipalIndex',
    'JainFirst.Native.StripAnalysis.CayleyStripIndex',
    'JainFirst.Native.StripAnalysis.DifferenceDecay',
    'JainFirst.Native.StripAnalysis.FrameTransport',
    'JainFirst.Native.StripAnalysis.GeometricTailFrame',
    'JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow',
    'JainFirst.Native.StripAnalysis.RelativeCompanionComplexWindow',
    'JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity',
    'JainFirst.Native.StripAnalysis.RelativeSardSmalePullback',
    'JainFirst.Native.StripAnalysis.SquareIntegrable',
    'JainFirst.Native.StripAnalysis.StripBinaryProductCarrier',
    'JainFirst.Native.StripAnalysis.StripBoundaryFrameCompactification',
    'JainFirst.Native.StripAnalysis.StripBoundarySignParity',
    'JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol',
    'JainFirst.Native.StripAnalysis.StripDirectionalParametrix',
    'JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex',
    'JainFirst.Native.StripAnalysis.StripEuclideanPlateauIndex',
    'JainFirst.Native.StripAnalysis.StripExteriorSpliceWeight',
    'JainFirst.Native.StripAnalysis.StripFibreSpliceOperator',
    'JainFirst.Native.StripAnalysis.StripFiniteFibreSplice',
    'JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice',
    'JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison',
    'JainFirst.Native.StripAnalysis.StripJetParameter',
    'JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds',
    'JainFirst.Native.StripAnalysis.StripRecoveryVelocityBounds',
    'JainFirst.Native.StripAnalysis.StripSmoothWeightSplice',
    'JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds',
    'JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant',
    'JainFirst.Native.StripAnalysis.StripThreePieceCutoffs',
    'JainFirst.Native.StripAnalysis.StripThreePieceDefect',
    'JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps',
    'JainFirst.Native.StripAnalysis.StripUnitaryBoundaryPairing',
    'JainFirst.Native.StripAnalysis.StripUnitaryRealFrames',
    'JainFirst.Native.StripAnalysis.TailFrame',
    'JainFirst.Native.StripAnalysis.WeightedComplexTests',
    'JainFirst.Native.StripAnalysis.WeightedJetDerivative',
    'JainFirst.Native.StripCenterRegularNeighborhood',
    'JainFirst.Native.StripChartShiftFamily',
    'JainFirst.Native.StripCompanionSeparation',
    'JainFirst.Native.StripCompanionUniversalDetection',
    'JainFirst.Native.StripForwardPhaseSlice',
    'JainFirst.Native.StripLocalPhaseQuotient',
    'JainFirst.Native.StripPerturbationWindow',
    'JainFirst.Native.StripPhaseChartAssembly',
    'JainFirst.Native.StripQuotientChartAssembly',
    'JainFirst.Native.StripReversalClass',
    'JainFirst.Native.StripReversalFixedEnds',
    'JainFirst.Native.StripReversalIndexEnergy',
    'JainFirst.Native.StripReversalIsolated',
    'JainFirst.Native.WeightedAmbientHilbertAction',
    'JainFirst.NativeInterface.V2.StripSectionChartRelative',
    'JainFirst.NativeInterface.V2.StripSectionChartRestriction',
    'JainFirst.NativeStripAnalyticEnergyGap',
    'JainFirst.NativeStripBoundedCutEnergy',
    'JainFirst.NativeStripExteriorCuts',
    'JainFirst.NativeStripNeckAtChord',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualCoreRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation',
    'JainFirst.Pairwise.CobordismFixedBoundaryAffineCentreResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryAmbientDifferenceDecay',
    'JainFirst.Pairwise.CobordismFixedBoundaryAmbientJetRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseUniqueness',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreMixedJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol',
    'JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonEndJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactAmbientCompanion',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactHomotopy',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCountableRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndEnergy',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyFiniteEndRate',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyFramedEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteTubeWindow',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteVariation',
    'JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm',
    'JainFirst.Pairwise.CobordismFixedBoundaryGlobalCoefficients',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertAmbientDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointFromRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointSectionAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalFromRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertWeightedAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryIncomingPlanarAngleCaps',
    'JainFirst.Pairwise.CobordismFixedBoundaryIncomingTraceFactor',
    'JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeCompression',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeCoreRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeEndResidualTransport',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeProjection',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeStripReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEndInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeWeightedRecovery',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointLocalRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRealization',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRecoveredRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection',
    'JainFirst.Pairwise.CobordismFixedBoundaryOrderedEndRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedAt',
    'JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedDerivative',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalCentreComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalResidualTransport',
    'JainFirst.Pairwise.CobordismFixedBoundaryProductTracePlanes',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredJetNorm',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRealizedRegularity',
    'JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRegularityLabels',
    'JainFirst.Pairwise.CobordismFixedBoundaryResidualTangent',
    'JainFirst.Pairwise.CobordismFixedBoundaryRestrictedJointRealization',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactReadoutAttachment',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryReweightSection',
    'JainFirst.Pairwise.CobordismFixedBoundarySameEndRegularityCover',
    'JainFirst.Pairwise.CobordismFixedBoundarySameFibreResidualProduct',
    'JainFirst.Pairwise.CobordismFixedBoundarySameFibreSymbol',
    'JainFirst.Pairwise.CobordismFixedBoundarySmoothAmbientAction',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedVariation',
    'JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal',
    'JainFirst.Pairwise.CobordismFixedBoundaryTraceSliceInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryTubeInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice',
    'JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedIndex',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel',
    'JainFirst.Pairwise.CobordismFixedBoundaryWeightedSideTangent',
    'JainFirst.Pairwise.ContinuationChartCaps',
    'JainFirst.Pairwise.ContinuationFullWindowArea',
    'JainFirst.Pairwise.ContinuationNativeCappedClass',
    'JainFirst.Pairwise.ContinuationNativeClassArea',
    'JainFirst.Pairwise.ContinuationNativeClassBoundary',
    'JainFirst.Pairwise.ContinuationNativeLabelledClass',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachment',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper',
    'JainFirst.Pairwise.CylindricalGraphFredholm',
    'JainFirst.Pairwise.CylindricalGraphFredholmEnds',
    'JainFirst.Pairwise.CylindricalGraphFredholmTangents',
    'JainFirst.Pairwise.CylindricalGraphFredholmTransversality',
    'JainFirst.Pairwise.CylindricalGraphFredholmWeight',
    'JainFirst.Pairwise.DiscreteLaurentCounts',
    'JainFirst.Pairwise.GraphStageDiscDegrees',
    'JainFirst.Pairwise.GraphStageNativeMaslov',
    'JainFirst.Pairwise.GraphVertexNativeMaslov',
    'JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness',
    'JainFirst.Pairwise.HamiltonianImageContinuationCurvature',
    'JainFirst.Pairwise.HamiltonianImageContinuationEndWindows',
    'JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip',
    'JainFirst.Pairwise.HamiltonianImageContinuationVariation',
    'JainFirst.Pairwise.InvolutiveScalarCounts',
    'JainFirst.Pairwise.LaurentCoefficientUnits',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase',
    'JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound',
    'JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase',
    'JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections',
    'JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex',
    'JainFirst.Pairwise.MixedStageCompatibleAxisSpan',
    'JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles',
    'JainFirst.Pairwise.MixedStageCompatibleCoreFredholm',
    'JainFirst.Pairwise.MixedStageCompatibleCoreMap',
    'JainFirst.Pairwise.MixedStageCompatibleCoreNativeChartTransition',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTrace',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationFrameField',
    'JainFirst.Pairwise.MixedStageCompatibleCoreRotationTransitionBounds',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCompactPrincipal',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialEndFrame',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube',
    'JainFirst.Pairwise.MixedStageCompatibleCoreSpatialZerothEnd',
    'JainFirst.Pairwise.MixedStageCompatibleCoreTranslationAmbientJets',
    'JainFirst.Pairwise.MixedStageStageMaslovDegree',
    'JainFirst.Pairwise.MixedStageVertexMaslovDegree',
    'JainFirst.Pairwise.NativeBaseStageOriginalPacket',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleFamily',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleReadback',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleRegion',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleVisits',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily',
    'JainFirst.Pairwise.NativeCylindricalAlignedChords',
    'JainFirst.Pairwise.NativeCylindricalAlignedCongruence',
    'JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry',
    'JainFirst.Pairwise.NativeCylindricalAlignedFamily',
    'JainFirst.Pairwise.NativeCylindricalAlignedReadback',
    'JainFirst.Pairwise.NativeCylindricalAlignedSeed',
    'JainFirst.Pairwise.NativeCylindricalAlignedWindow',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharacters',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace',
    'JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper',
    'JainFirst.Pairwise.NativeCylindricalBrokenClasses',
    'JainFirst.Pairwise.NativeCylindricalBrokenNecks',
    'JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration',
    'JainFirst.Pairwise.NativeCylindricalBrokenRetained',
    'JainFirst.Pairwise.NativeCylindricalBrokenWeights',
    'JainFirst.Pairwise.NativeCylindricalCommonWeightPicker',
    'JainFirst.Pairwise.NativeCylindricalEndAmbientMap',
    'JainFirst.Pairwise.NativeCylindricalFactorContracts',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinates',
    'JainFirst.Pairwise.NativeCylindricalFactorDiscArea',
    'JainFirst.Pairwise.NativeCylindricalFactorLower',
    'JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemaining',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingArea',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding',
    'JainFirst.Pairwise.NativeCylindricalFactorTransport',
    'JainFirst.Pairwise.NativeCylindricalFactorTrine',
    'JainFirst.Pairwise.NativeCylindricalGraphFiniteChords',
    'JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight',
    'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
    'JainFirst.Pairwise.NativeCylindricalJointCapAssembly',
    'JainFirst.Pairwise.NativeCylindricalMemberCapAssembly',
    'JainFirst.Pairwise.NativeCylindricalMemberRateTransport',
    'JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData',
    'JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer',
    'JainFirst.Pairwise.NativeCylindricalRetainedSpectralWeight',
    'JainFirst.Pairwise.NativeCylindricalRigidNecks',
    'JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity',
    'JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity',
    'JainFirst.Pairwise.NativeGraphCylinder',
    'JainFirst.Pairwise.NativeGraphImageCoefficients',
    'JainFirst.Pairwise.NativeHeightCompletedReversal',
    'JainFirst.Pairwise.NativeHeightCompletedSwap',
    'JainFirst.Pairwise.NativeHeightDegreeSupport',
    'JainFirst.Pairwise.NativeHeightFiniteLaurentCount',
    'JainFirst.Pairwise.NativeHeightFiniteSymmetry',
    'JainFirst.Pairwise.NativeHeightFiniteVertex',
    'JainFirst.Pairwise.NativeImageCylinderCoefficients',
    'JainFirst.Pairwise.NativeStageCommonTorusDeterminantData',
    'JainFirst.Pairwise.NativeStageCommonTorusGaussRange',
    'JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison',
    'JainFirst.Pairwise.NativeTorusDegreeArea',
    'JainFirst.Pairwise.NativeVertexAntipodalCharacter',
    'JainFirst.Pairwise.NativeVertexAntipodalDegrees',
    'JainFirst.Pairwise.NativeVertexCompletedCharacter',
    'JainFirst.Pairwise.NativeVertexDegreeArea',
    'JainFirst.Pairwise.NativeVertexLaurentCount',
    'JainFirst.Pairwise.NativeVertexSwapDegrees',
    'JainFirst.Pairwise.NativeVertexSwapIntegerDegrees',
    'JainFirst.Pairwise.OrdinaryStageBaseEndApplication',
    'JainFirst.Pairwise.OrdinaryStageBaseEndBlockGap',
    'JainFirst.Pairwise.OrdinaryStageBaseEndFrame',
    'JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate',
    'JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral',
    'JainFirst.Pairwise.SemilinearVertexCancellation',
    'JainFirst.Pairwise.StripComparisonRegularPoints',
    'JainFirst.Pairwise.TrineBoundaryFrameSigns',
    'JainFirst.Pairwise.TrineBoundaryRotationFrames',
    'JainFirst.Pairwise.TrineConcentrationBudget',
    'JainFirst.Pairwise.TrineConcentrationBudgetFinite',
    'JainFirst.Pairwise.TrineConcentrationBudgetInterior',
    'JainFirst.Pairwise.TrineContinuationClassArea',
    'JainFirst.Pairwise.TrineEquatorDiscArea',
    'JainFirst.Pairwise.TrineFirstBubbleEnergy',
    'JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite',
    'JainFirst.Pairwise.TrineHeightChainEnergy',
    'JainFirst.Pairwise.TrineHeightChainIndex',
    'JainFirst.Pairwise.TrineHeightClosedChainIndex',
    'JainFirst.Pairwise.TrineHeightCoherentIndexPhase',
    'JainFirst.Pairwise.TrineHeightCrossCircleFinite',
    'JainFirst.Pairwise.TrineHeightCrossCircleSymmetry',
    'JainFirst.Pairwise.TrineHeightDecayAcceptance',
    'JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy',
    'JainFirst.Pairwise.TrineHeightEnergyGap',
    'JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy',
    'JainFirst.Pairwise.TrineHeightFamilyParity',
    'JainFirst.Pairwise.TrineHeightFamilyParityAcceptance',
    'JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance',
    'JainFirst.Pairwise.TrineHeightGluingClass',
    'JainFirst.Pairwise.TrineHeightGluingClassNative',
    'JainFirst.Pairwise.TrineHeightGluingCompactNeck',
    'JainFirst.Pairwise.TrineHeightGluingComponents',
    'JainFirst.Pairwise.TrineHeightGluingConvergence',
    'JainFirst.Pairwise.TrineHeightGluingCorrectedFamily',
    'JainFirst.Pairwise.TrineHeightGluingCorrection',
    'JainFirst.Pairwise.TrineHeightGluingFiniteClass',
    'JainFirst.Pairwise.TrineHeightGluingFiniteFamily',
    'JainFirst.Pairwise.TrineHeightGluingFiniteRegular',
    'JainFirst.Pairwise.TrineHeightGluingFixedWeight',
    'JainFirst.Pairwise.TrineHeightGluingHomotopy',
    'JainFirst.Pairwise.TrineHeightGluingInverse',
    'JainFirst.Pairwise.TrineHeightGluingInverseCoefficients',
    'JainFirst.Pairwise.TrineHeightGluingInverseOperators',
    'JainFirst.Pairwise.TrineHeightGluingIsolated',
    'JainFirst.Pairwise.TrineHeightGluingIsolatedPair',
    'JainFirst.Pairwise.TrineHeightGluingLocalModels',
    'JainFirst.Pairwise.TrineHeightGluingMiddle',
    'JainFirst.Pairwise.TrineHeightGluingNativeCurve',
    'JainFirst.Pairwise.TrineHeightGluingNativeFinite',
    'JainFirst.Pairwise.TrineHeightGluingNativeIndex',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearBackground',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearData',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearNeck',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearNewton',
    'JainFirst.Pairwise.TrineHeightGluingNonlinearTube',
    'JainFirst.Pairwise.TrineHeightGluingNonstationary',
    'JainFirst.Pairwise.TrineHeightGluingOffset',
    'JainFirst.Pairwise.TrineHeightGluingOffsetData',
    'JainFirst.Pairwise.TrineHeightGluingOffsetResidual',
    'JainFirst.Pairwise.TrineHeightGluingOffsetUniform',
    'JainFirst.Pairwise.TrineHeightGluingParameterBackground',
    'JainFirst.Pairwise.TrineHeightGluingParameterOffset',
    'JainFirst.Pairwise.TrineHeightGluingParameterReadout',
    'JainFirst.Pairwise.TrineHeightGluingPatchTube',
    'JainFirst.Pairwise.TrineHeightGluingProperness',
    'JainFirst.Pairwise.TrineHeightGluingPropernessFinite',
    'JainFirst.Pairwise.TrineHeightGluingRegular',
    'JainFirst.Pairwise.TrineHeightGluingSeparation',
    'JainFirst.Pairwise.TrineHeightGluingSmoothOffset',
    'JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground',
    'JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout',
    'JainFirst.Pairwise.TrineHeightGluingSpliceTube',
    'JainFirst.Pairwise.TrineHeightGluingSplicedCentral',
    'JainFirst.Pairwise.TrineHeightGluingSplicedFinite',
    'JainFirst.Pairwise.TrineHeightGluingSplicedProfiles',
    'JainFirst.Pairwise.TrineHeightGluingSplicedSource',
    'JainFirst.Pairwise.TrineHeightGluingStationary',
    'JainFirst.Pairwise.TrineHeightGluingTails',
    'JainFirst.Pairwise.TrineHeightIndexOneCompactness',
    'JainFirst.Pairwise.TrineHeightIndexOneConcentration',
    'JainFirst.Pairwise.TrineHeightIndexOneConvergence',
    'JainFirst.Pairwise.TrineHeightIndexOneFiniteness',
    'JainFirst.Pairwise.TrineHeightIndexOneIsolation',
    'JainFirst.Pairwise.TrineHeightIsolatedEnergy',
    'JainFirst.Pairwise.TrineHeightIsolatedSymmetries',
    'JainFirst.Pairwise.TrineHeightLowEnergyConvergence',
    'JainFirst.Pairwise.TrineHeightLowEnergyProfiles',
    'JainFirst.Pairwise.TrineHeightOffCenterEnergy',
    'JainFirst.Pairwise.TrineHeightOrientation',
    'JainFirst.Pairwise.TrineHeightParityAcceptance',
    'JainFirst.Pairwise.TrineHeightRegularIndexPositive',
    'JainFirst.Pairwise.TrineHeightRelativeChainIndex',
    'JainFirst.Pairwise.TrineHeightSelectedBubbleFree',
    'JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget',
    'JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain',
    'JainFirst.Pairwise.TrineHeightSelectedConservation',
    'JainFirst.Pairwise.TrineHeightSelectedEndpoints',
    'JainFirst.Pairwise.TrineHeightSelectedIndexPhase',
    'JainFirst.Pairwise.TrineHeightSelectedNonempty',
    'JainFirst.Pairwise.TrineHeightSelectedProfileIndices',
    'JainFirst.Pairwise.TrineHeightSelectedProfiles',
    'JainFirst.Pairwise.TrineHeightSignedIndexAdditivity',
    'JainFirst.Pairwise.TrineHeightSingleSelectedConvergence',
    'JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness',
    'JainFirst.Pairwise.TrineHeightStationaryLocal',
    'JainFirst.Pairwise.TrineHeightStationaryRegularity',
    'JainFirst.Pairwise.TrineHeightStationaryTube',
    'JainFirst.Pairwise.TrineHeightStationaryWeight',
    'JainFirst.Pairwise.TrineHeightSubdiscCompactness',
    'JainFirst.Pairwise.TrineHeightTailC1',
    'JainFirst.Pairwise.TrineHeightWeightedCarrier',
    'JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite',
    'JainFirst.Pairwise.TrineHeightWholeFibreFinite',
    'JainFirst.Pairwise.TrineKleinFreeness',
    'JainFirst.Pairwise.TrineKleinHilbertActionSupport',
    'JainFirst.Pairwise.TrineKleinHilbertAmbientAction',
    'JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity',
    'JainFirst.Pairwise.TrineKleinHilbertDerivative',
    'JainFirst.Pairwise.TrineKleinHilbertFamily',
    'JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite',
    'JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection',
    'JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter',
    'JainFirst.Pairwise.TrineKleinHilbertHeightNativeCurve',
    'JainFirst.Pairwise.TrineKleinHilbertHeightNativeGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance',
    'JainFirst.Pairwise.TrineKleinHilbertHeightParity',
    'JainFirst.Pairwise.TrineKleinHilbertHeightRegularData',
    'JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection',
    'JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightStationary',
    'JainFirst.Pairwise.TrineKleinHilbertHeightSubdiscFinite',
    'JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing',
    'JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite',
    'JainFirst.Pairwise.TrineKleinHilbertJointCenter',
    'JainFirst.Pairwise.TrineKleinHilbertPhysicalSection',
    'JainFirst.Pairwise.TrineKleinHilbertSpatialSection',
    'JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter',
    'JainFirst.Pairwise.TrineKleinParameterDerivative',
    'JainFirst.Pairwise.TrineKleinPerturbationWindow',
    'JainFirst.Pairwise.TrineNativeAreaPeriods',
    'JainFirst.Pairwise.TrineNativeAreaRestrictions',
    'JainFirst.Pairwise.TrineNativeCompanionFreeRegion',
    'JainFirst.Pairwise.TrineNativeCompanionSeparation',
    'JainFirst.Pairwise.TrineNativeDeterminantMaslov',
    'JainFirst.Pairwise.TrineNativeSignedBlockClass',
    'JainFirst.Pairwise.TrineNativeThomChainClass',
    'JainFirst.Pairwise.TrineNormalizedEndComplexFrame',
    'JainFirst.Pairwise.TrinePhysicalWeightedCarrier',
    'JainFirst.Pairwise.TrineRelativeChordStratum',
    'JainFirst.Pairwise.TrineRelativeJointCenter',
    'JainFirst.Pairwise.TrineRelativeRegularSelection',
    'JainFirst.Pairwise.TrineSpatialAveragedKernel',
    'JainFirst.Pairwise.TrineSpatialAveragedPhase',
    'JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients',
    'JainFirst.Pairwise.TrineSpatialBoundaryWeakChart',
    'JainFirst.Pairwise.TrineSpatialCappedPhase',
    'JainFirst.Pairwise.TrineSpatialCappedPhaseClass',
    'JainFirst.Pairwise.TrineSpatialCappedPhaseIndex',
    'JainFirst.Pairwise.TrineSpatialCenteredRegularity',
    'JainFirst.Pairwise.TrineSpatialChordDeterminantSection',
    'JainFirst.Pairwise.TrineSpatialChordEndNormalization',
    'JainFirst.Pairwise.TrineSpatialClosedChainThom',
    'JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry',
    'JainFirst.Pairwise.TrineSpatialCoherentCappedPhase',
    'JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle',
    'JainFirst.Pairwise.TrineSpatialCompatiblePrincipal',
    'JainFirst.Pairwise.TrineSpatialFeatureL2',
    'JainFirst.Pairwise.TrineSpatialFredholmCenter',
    'JainFirst.Pairwise.TrineSpatialFrozenWindow',
    'JainFirst.Pairwise.TrineSpatialGeometricChainWinding',
    'JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence',
    'JainFirst.Pairwise.TrineSpatialGeometricIndexData',
    'JainFirst.Pairwise.TrineSpatialGluingClass',
    'JainFirst.Pairwise.TrineSpatialGluingClassClocks',
    'JainFirst.Pairwise.TrineSpatialGluingCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorActual',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorModels',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorNonlinear',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorReadback',
    'JainFirst.Pairwise.TrineSpatialGluingCommutatorTails',
    'JainFirst.Pairwise.TrineSpatialGluingConvergence',
    'JainFirst.Pairwise.TrineSpatialGluingDirectional',
    'JainFirst.Pairwise.TrineSpatialGluingFibreRadius',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeight',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel',
    'JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse',
    'JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators',
    'JainFirst.Pairwise.TrineSpatialGluingInverse',
    'JainFirst.Pairwise.TrineSpatialGluingNativeCurve',
    'JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndex',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexPhase',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient',
    'JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice',
    'JainFirst.Pairwise.TrineSpatialGluingNeckControl',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearEquation',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearReadout',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearTails',
    'JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole',
    'JainFirst.Pairwise.TrineSpatialGluingOffsetReadout',
    'JainFirst.Pairwise.TrineSpatialGluingParameterBackground',
    'JainFirst.Pairwise.TrineSpatialGluingParameterCoefficients',
    'JainFirst.Pairwise.TrineSpatialGluingParameterJets',
    'JainFirst.Pairwise.TrineSpatialGluingParameterOffset',
    'JainFirst.Pairwise.TrineSpatialGluingParameterReadout',
    'JainFirst.Pairwise.TrineSpatialGluingPatchActual',
    'JainFirst.Pairwise.TrineSpatialGluingPatchBounds',
    'JainFirst.Pairwise.TrineSpatialGluingPatchFeatures',
    'JainFirst.Pairwise.TrineSpatialGluingPatchMaps',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGauge',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeActual',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeNeighborhood',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes',
    'JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource',
    'JainFirst.Pairwise.TrineSpatialGluingProperness',
    'JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient',
    'JainFirst.Pairwise.TrineSpatialGluingReadout',
    'JainFirst.Pairwise.TrineSpatialGluingReadoutEnds',
    'JainFirst.Pairwise.TrineSpatialGluingRegular',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothInverse',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact',
    'JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedCentral',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles',
    'JainFirst.Pairwise.TrineSpatialGluingSplicedProjection',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryComparison',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryCovariance',
    'JainFirst.Pairwise.TrineSpatialGluingStationaryFeatures',
    'JainFirst.Pairwise.TrineSpatialGluingTrace',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjection',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets',
    'JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated',
    'JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity',
    'JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex',
    'JainFirst.Pairwise.TrineSpatialHeightCommonWeight',
    'JainFirst.Pairwise.TrineSpatialHeightDeterminantReadout',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyIndex',
    'JainFirst.Pairwise.TrineSpatialHeightFamilyWeight',
    'JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames',
    'JainFirst.Pairwise.TrineSpatialHeightTranslationPhase',
    'JainFirst.Pairwise.TrineSpatialIndexActualPair',
    'JainFirst.Pairwise.TrineSpatialIndexAxisGram',
    'JainFirst.Pairwise.TrineSpatialIndexBoundaryFrames',
    'JainFirst.Pairwise.TrineSpatialIndexFredholm',
    'JainFirst.Pairwise.TrineSpatialIndexFromProjections',
    'JainFirst.Pairwise.TrineSpatialIndexHeightNativePair',
    'JainFirst.Pairwise.TrineSpatialIndexLimitInvertibility',
    'JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry',
    'JainFirst.Pairwise.TrineSpatialIndexModelGaugePair',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionDecay',
    'JainFirst.Pairwise.TrineSpatialIndexProjectionFrames',
    'JainFirst.Pairwise.TrineSpatialIndexRelative',
    'JainFirst.Pairwise.TrineSpatialIndexTraceFeatureTails',
    'JainFirst.Pairwise.TrineSpatialIsolatedIndex',
    'JainFirst.Pairwise.TrineSpatialMaslovBoundary',
    'JainFirst.Pairwise.TrineSpatialMaslovCommonFrames',
    'JainFirst.Pairwise.TrineSpatialMaslovCompatibleGauge',
    'JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy',
    'JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames',
    'JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout',
    'JainFirst.Pairwise.TrineSpatialMaslovRoundFrame',
    'JainFirst.Pairwise.TrineSpatialMaslovRoundPrincipal',
    'JainFirst.Pairwise.TrineSpatialMaslovWinding',
    'JainFirst.Pairwise.TrineSpatialNativeAmbientJets',
    'JainFirst.Pairwise.TrineSpatialNativeLocalCoverage',
    'JainFirst.Pairwise.TrineSpatialNativeOpenCharts',
    'JainFirst.Pairwise.TrineSpatialNativeOpenImage',
    'JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart',
    'JainFirst.Pairwise.TrineSpatialNativePhaseSlice',
    'JainFirst.Pairwise.TrineSpatialNativeReadoutTopology',
    'JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart',
    'JainFirst.Pairwise.TrineSpatialNativeRecovery',
    'JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity',
    'JainFirst.Pairwise.TrineSpatialNativeShiftDerivative',
    'JainFirst.Pairwise.TrineSpatialNativeShiftOrbit',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationDecay',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationField',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationKernel',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds',
    'JainFirst.Pairwise.TrineSpatialNativeTranslationTrace',
    'JainFirst.Pairwise.TrineSpatialNativeZeroCriterion',
    'JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding',
    'JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood',
    'JainFirst.Pairwise.TrineSpatialNativeZeroTopology',
    'JainFirst.Pairwise.TrineSpatialNormalizedComplexFrame',
    'JainFirst.Pairwise.TrineSpatialNormalizedEndReadout',
    'JainFirst.Pairwise.TrineSpatialPointPhase',
    'JainFirst.Pairwise.TrineSpatialPrescribedEndFactors',
    'JainFirst.Pairwise.TrineSpatialRelativeChainThom',
    'JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry',
    'JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase',
    'JainFirst.Pairwise.TrineSpatialRoundPhasePrism',
    'JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes',
    'JainFirst.Pairwise.TrineSpatialSectionHeightFredholm',
    'JainFirst.Pairwise.TrineSpatialSectionHeightGauge',
    'JainFirst.Pairwise.TrineSpatialUniformRelativeIndex',
    'JainFirst.Pairwise.TrineSpatialWeightedReadout',
    'JainFirst.Pairwise.TrineSpatialZeroBoundary',
    'JainFirst.Pairwise.TrineSpatialZeroEnergy',
    'JainFirst.Pairwise.TrineSpatialZeroRegularity',
    'JainFirst.Pairwise.TrineSpatialZeroRepresentation',
    'JainFirst.Pairwise.TrineSpatialZeroStrip',
    'JainFirst.PaperFaithful.Pearl.CappedSquareMaps',
    'JainFirst.PaperFaithful.Pearl.CappedSquareSource',
    'JainFirst.PaperFaithful.Pearl.MixedHalfSquareCaps',
    'JainFirst.PaperFaithful.Pearl.ProjectedCappedClassNaturality',
    'JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass',
    'JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap',
    'JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping',
    'JainFirst.PaperFaithful.Pearl.SelfChordCappedClassNaturality',
    'JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoTameBounds',
    'JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart',
    'JainFirst.PinchedStripHomotopySource',
    'JainFirst.PolygonFredholmSlice',
    'JainFirst.StripBubble4Blowup',
    'JainFirst.StripBubbleSphereWitness',
    'JainFirst.StripChartContinuation',
    'JainFirst.StripCompactnessClass',
    'JainFirst.StripIntrinsicCoefficients',
    'JainFirst.StripIntrinsicContinuation',
    'JainFirst.StripPrismNative',
    'JainFirst.StripPrismRelativeArea',
    'JainFirst.StripPrismSubdivision',
    'JainFirst.StripTwoEndLocalAction',
    'JainFirst.TiltedTorusNaturality',
    'JainFirst.Topology.LocalSliceOpenEmbedding',
    'JainFirst.TrineSphereRestriction',
    'JainFirst.Unconditional.ContinuationData.Interfaces',
    'JainFirst.Unconditional.ContinuationData.PerturbationCore',
    'JainFirst.Unconditional.ContinuationData.ScalarHilbert',
    'JainFirst.Unconditional.ContinuationWeight.CylindricalAllEnds',
    'JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral',
    'JainFirst.Unconditional.ContinuationWeight.Interfaces',
    'JainFirst.Unconditional.ContinuationWeight.Main',
    'JainFirst.Unconditional.ContinuationWeight.OrdinaryAllStages',
    'JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates',
    'JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.Basic',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryPuncture',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval',
    'JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps',
    'JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction',
    'JainFirst.Unconditional.CrossBlock.Compactness.CompactMass',
    'JainFirst.Unconditional.CrossBlock.Compactness.Concentration',
    'JainFirst.Unconditional.CrossBlock.Compactness.Cylinder',
    'JainFirst.Unconditional.CrossBlock.Compactness.DensityBound',
    'JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.Interfaces',
    'JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalBubble',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalSphere',
    'JainFirst.Unconditional.CrossBlock.Compactness.MassClosed',
    'JainFirst.Unconditional.CrossBlock.Compactness.NeckMatching',
    'JainFirst.Unconditional.CrossBlock.Compactness.Necks',
    'JainFirst.Unconditional.CrossBlock.Compactness.PlaneGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.PlaneLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.PrincipalLevel',
    'JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts',
    'JainFirst.Unconditional.CrossBlock.Compactness.SelectedProfiles',
    'JainFirst.Unconditional.CrossBlock.Compactness.SliceWidth',
    'JainFirst.Unconditional.CrossBlock.Compactness.SphereRemoval',
    'JainFirst.Unconditional.CrossBlock.Compactness.StripFillings',
    'JainFirst.Unconditional.CrossBlock.CrossIncoming',
    'JainFirst.Unconditional.CrossBlock.Energy.ChainIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.ChordAngles',
    'JainFirst.Unconditional.CrossBlock.Energy.ChordSquare',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorReduction',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorReductionFinal',
    'JainFirst.Unconditional.CrossBlock.Energy.FactorWinding',
    'JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps',
    'JainFirst.Unconditional.CrossBlock.Energy.LowerFactor',
    'JainFirst.Unconditional.CrossBlock.Energy.PairArea',
    'JainFirst.Unconditional.CrossBlock.Energy.PairAreaDisc',
    'JainFirst.Unconditional.CrossBlock.Energy.PairMonotoneDiscs',
    'JainFirst.Unconditional.CrossBlock.Energy.PairReduction',
    'JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.ProductPairSlices',
    'JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex',
    'JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndexCore',
    'JainFirst.Unconditional.CrossBlock.Energy.Selection',
    'JainFirst.Unconditional.CrossBlock.Energy.SliceCore',
    'JainFirst.Unconditional.CrossBlock.Energy.StripIndexFormula',
    'JainFirst.Unconditional.CrossBlock.Energy.UpperFactor',
    'JainFirst.Unconditional.CrossBlock.Energy.UpperSliceGeneration',
    'JainFirst.Unconditional.CrossBlock.Exclusion',
    'JainFirst.Unconditional.CrossBlock.Interface',
    'JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostLower',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere',
    'JainFirst.Unconditional.CrossBlock.Mass.BubbleCostUpper',
    'JainFirst.Unconditional.CrossBlock.Mass.Budget',
    'JainFirst.Unconditional.CrossBlock.Mass.EnergyConstancy',
    'JainFirst.Unconditional.CrossBlock.Mass.Literal',
    'JainFirst.Unconditional.CrossBlock.Mass.Reduction',
    'JainFirst.Unconditional.CrossBlock.MatchedChain',
    'JainFirst.Unconditional.CrossBlock.TotalIndex',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Chords',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Construction',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical',
    'JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm',
    'JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections',
    'JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Frozen',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Protection',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Readback',
    'JainFirst.Unconditional.CylindricalEndData.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Diffeomorph',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.FalseSeed',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Boundary.Structures',
    'JainFirst.Unconditional.CylindricalEndData.Collars',
    'JainFirst.Unconditional.CylindricalEndData.Construction',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Main',
    'JainFirst.Unconditional.CylindricalEndData.Escape.Neighbourhood',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Adapter',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AmbientAction',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AtVisit',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.JointCenters',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.Section',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.DatumJets',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Main',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Realized',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction',
    'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.Stratum',
    'JainFirst.Unconditional.CylindricalEndData.FirstLemmas',
    'JainFirst.Unconditional.CylindricalEndData.Gaps.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Gaps.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.AmbientAction',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.FinalFrameFamily',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.JointCentres',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.UniversalAt',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.WeightedAt',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Embeddings',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Generic',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Frame',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Main',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.ChartTransport',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic',
    'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Image',
    'JainFirst.Unconditional.CylindricalEndData.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Main',
    'JainFirst.Unconditional.CylindricalEndData.Members',
    'JainFirst.Unconditional.CylindricalEndData.Selection.Interfaces',
    'JainFirst.Unconditional.CylindricalEndData.Selection.Main',
    'JainFirst.Unconditional.CylindricalFredholm.FamilySections',
    'JainFirst.Unconditional.CylindricalFredholm.FamilyStripFamilies',
    'JainFirst.Unconditional.CylindricalFredholm.Main',
    'JainFirst.Unconditional.CylindricalFredholm.Statements',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Cross',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Aligned.Stationary',
    'JainFirst.Unconditional.CylindricalRegularity.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Bridge',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.PointwiseDerivative',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.SelectionTube',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Transfer',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeResidual',
    'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Atlas',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Classification',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.JointSection',
    'JainFirst.Unconditional.CylindricalRegularity.Cross.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Companion',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Symbol',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.SymbolFrame',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.EndStrip',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Fibre',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Generic',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Seed',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Packages',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Assembly',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Conjugation',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Reduction',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.SameFibreSplit',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.TracePlanes',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Coordinates',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.FlowBound',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.ModelChange',
    'JainFirst.Unconditional.CylindricalRegularity.Interfaces',
    'JainFirst.Unconditional.CylindricalRegularity.Main',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.ConstantModel',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.Family',
    'JainFirst.Unconditional.CylindricalRegularity.Stationary.Realization',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction',
    'JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts',
    'JainFirst.Unconditional.OrdinaryStage.ChordFiniteness',
    'JainFirst.Unconditional.OrdinaryStage.Interfaces',
    'JainFirst.Unconditional.OrdinaryStage.RoundBoundary',
    'JainFirst.Unconditional.OrdinaryStage.Selection',
    'JainFirst.Unconditional.Polygon.Index.AmbientMaslov',
    'JainFirst.Unconditional.Polygon.Index.GraphMaslov',
    'JainFirst.Unconditional.Polygon.Index.TorusMaslov',
    'JainFirst.Unconditional.SelectedEndJets.Interfaces',
    'JainFirst.Unconditional.SelectedEndJets.Main',
    'JainFirst.Unconditional.SelectedSection.Interfaces',
    'JainFirst.Unconditional.SelectedSection.Main',
    'JainFirst.Unconditional.SelectedSection.Planes',
    'JainFirst.Unconditional.SelectedWeight.ConsumerFit',
    'JainFirst.Unconditional.SelectedWeight.EndDecay',
    'JainFirst.Unconditional.SelectedWeight.Interfaces',
    'JainFirst.Unconditional.SelectedWeight.Main',
    'JainFirst.Unconditional.SelectedWeight.Spectral',
    'JainFirst.Unconditional.StagePerturbation.Collars',
    'JainFirst.Unconditional.StagePerturbation.ConsumerFit',
    'JainFirst.Unconditional.StagePerturbation.Family',
    'JainFirst.Unconditional.StagePerturbation.Interfaces',
    'JainFirst.Unconditional.StagePerturbation.Main',
    'JainFirst.Unconditional.StagePerturbation.Visits',
    'JainFirst.Unconditional.StageRegularity.Centers.JointCenters',
    'JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred',
    'JainFirst.Unconditional.StageRegularity.Frame.RelativeFrameJetIdentity',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialAmbientJetBound',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialCoordinateJets',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameChange',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameJetBound',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameTrace',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialOffCentre',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery',
    'JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate',
    'JainFirst.Unconditional.StageRegularity.Interfaces',
    'JainFirst.Unconditional.StageRegularity.Joint.Coefficients',
    'JainFirst.Unconditional.StageRegularity.Joint.ParameterDerivative',
    'JainFirst.Unconditional.StageRegularity.Joint.Partials',
    'JainFirst.Unconditional.StageRegularity.Joint.Section',
    'JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace',
    'JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage',
    'JainFirst.Unconditional.StageRegularity.Readout.WeightedReadout',
    'JainFirst.Unconditional.StageRegularity.Residual.Carrier',
    'JainFirst.Unconditional.StageRegularity.Universal.AmbientAction',
    'JainFirst.Unconditional.StageRegularity.Universal.AtVisit',
    'JainFirst.Unconditional.StageRegularity.Universal.JointOnto',
}:return 10000
    return 6144 if module=='JainFirst.DiscRotatingFredholm' else 4096

def package_options(module,node):
    """The options declared by the exact pinned library's Lake configuration."""
    if node['root'].name=='mathlib' and module.split('.')[0] in {'Mathlib','Archive','Counterexamples'}:
        return ['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true','-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500']
    if node['root'].name=='TauCeti' and module.split('.')[0]=='TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.unusedVariables.analyzeTactics=true',
                '-Dweak.linter.style.longFile=1500','-Dweak.linter.style.longFileDefValue=1500',
                '-Dweak.linter.style.header=true','-DwarningAsError=true']
    return []

def package_configuration(node):
    if node['root']==REPO:return {}
    return {str(p):sha(p) for name in ['lakefile.lean','lakefile.toml','lean-toolchain','lake-manifest.json']
            if (p:=node['root']/name).exists()}

def archive_receipt(module):
    old=RECEIPTS/(module+'.json')
    if not old.exists():return
    history=RECEIPTS/'history';history.mkdir(exist_ok=True)
    stem=module+'.'+sha(old)
    (history/(stem+'.json')).write_bytes(old.read_bytes())
    log=LOGS/(module+'.log')
    if log.exists():(history/(stem+'.log')).write_bytes(log.read_bytes())

def strip_comments(s):
    out=[]; i=0; nesting=0
    while i<len(s):
        if s[i:i+2]=='/-':nesting+=1;i+=2
        elif nesting and s[i:i+2]=='-/':nesting-=1;i+=2
        elif nesting:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    return ''.join(out)

def imports(source):
    # Imports occur only in the header; a very large body need not be scanned.
    body=source.read_text()
    cut=re.search(r'(?m)^\s*(?:public section|namespace |open |noncomputable |section |variable |def |theorem |abbrev |instance |structure |class |set_option )',body)
    text=strip_comments(body[:cut.start()] if cut else body)
    result=[]
    for line in text.splitlines():
        if not line.strip() or line.strip() in {'module','prelude'}:continue
        m=re.match(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$',line)
        if m:
            for name in m.group(1).split():
                if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',name):result.append(name)
        else:break
    return result

def locate(module):
    rel=pathlib.Path(*module.split('.'))
    for root,out in zip(ROOTS,BUILDROOTS):
        src=(root/rel).with_suffix('.lean')
        if src.exists():return src,(out/rel).with_suffix('.olean'),root
    if (BUILTIN/rel).with_suffix('.olean').exists():return None,None,None
    raise FileNotFoundError('Cannot resolve '+module)

def closure(targets):
    nodes={}
    def visit(m):
        if m in nodes:return
        src,out,root=locate(m)
        if src is None:return
        nodes[m]={'source':src,'output':out,'root':root,'imports':imports(src)}
        for d in nodes[m]['imports']:visit(d)
    for m in targets:visit(m)
    return nodes

def configure_source_replay(nodes):
    """Mark every descendant of a changed-source seed, regardless of artifact bytes.

    These modules require a genuine local compiler invocation carrying a current
    recursive source certificate. The policy is durable across scheduler restarts;
    a successful direct-input-only receipt can never discharge this requirement.
    """
    global _SOURCE_REPLAY_NODES, _SOURCE_REPLAY_AFFECTED
    policy=json.loads(SOURCE_REPLAY_POLICY.read_text())
    if policy.get('schema')!='forced-transitive-source-replay-v1':
        raise ValueError('Unrecognized transitive source replay policy')
    seeds=set(policy['seeds']);memo={};visiting=set()
    def affected(m):
        if m not in nodes:return False
        if m in memo:return memo[m]
        if m in visiting:raise ValueError('Source import cycle: '+m)
        visiting.add(m)
        result=m in seeds or any(affected(d) for d in nodes[m]['imports'])
        visiting.remove(m);memo[m]=result
        return result
    _SOURCE_REPLAY_NODES=dict(nodes)
    _SOURCE_REPLAY_AFFECTED={m for m in nodes if affected(m)}
    return set(_SOURCE_REPLAY_AFFECTED)

def source_replay_required(module):
    if module not in _SOURCE_REPLAY_NODES:
        merged=dict(_SOURCE_REPLAY_NODES);merged.update(closure([module]))
        configure_source_replay(merged)
    return module in _SOURCE_REPLAY_AFFECTED

def transitive_source_certificate(module):
    """Hash the present complete source DAG, configurations and compiler.

    Digests are per module: changing Core cannot change the digest of its Frames
    ancestors. Each invocation rereads sources/configuration; no fingerprint is
    cached across a compiler run or across receipt validation calls.
    """
    source_replay_required(module)
    memo={};visiting=set();package_configs={}
    configs={str(p):sha(p) for p in CONFIGS}
    compiler=sha(LEAN)
    if compiler!=COMPILER_SHA:raise ValueError('Compiler changed during replay')
    def digest(m):
        if m in memo:return memo[m]
        if m not in _SOURCE_REPLAY_NODES:
            if locate(m)[0] is not None:raise ValueError('Source graph is incomplete: '+m)
            payload={'builtin':m,'compiler':compiler}
        else:
            if m in visiting:raise ValueError('Source import cycle: '+m)
            visiting.add(m);node=_SOURCE_REPLAY_NODES[m]
            if imports(node['source'])!=node['imports']:
                raise ValueError('Source import header changed during replay: '+m)
            root=str(node['root'])
            if root not in package_configs:package_configs[root]=package_configuration(node)
            payload={'module':m,'source':str(node['source']),
                     'source_sha256':sha(node['source']),
                     'configuration':configs,'packageConfiguration':package_configs[root],
                     'packageOptions':package_options(m,node),'compiler':compiler,
                     'imports':[[d,digest(d)] for d in node['imports']]}
            visiting.remove(m)
        memo[m]=hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        return memo[m]
    value=digest(module)
    return {'schema':SOURCE_REPLAY_SCHEMA,'module':module,'sha256':value,
            'source_modules':sum(m in _SOURCE_REPLAY_NODES for m in memo)}

def source_replay_receipt_current(module,node,receipt):
    """Validate a fresh invocation certificate, without accepting peer reuse."""
    if not source_replay_required(module):return True
    try:
        if receipt.get('verificationKind'):return False
        replay=receipt['sourceReplay']
        if replay.get('kind')!='fresh-compiler':return False
        if not isinstance(replay.get('strictInvocation'),bool):return False
        if replay['before']!=replay['after']:return False
        if replay['after']!=transitive_source_certificate(module):return False
        if not (isinstance(replay.get('started_unix_time'),(int,float)) and
                isinstance(replay.get('finished_unix_time'),(int,float)) and
                replay['started_unix_time']<=replay['finished_unix_time']):return False
        declared=package_options(module,node)
        expected=[str(LEAN),'-j1','-M'+str(module_memory_mib(module))]+declared
        if replay['strictInvocation']:expected+=['-DwarningAsError=true']
        expected+=['-o',str(node['output']),'-i',str(node['output'].with_suffix('.ilean')),str(node['source'])]
        if receipt.get('command')!=expected:return False
        if receipt.get('warningAsError')!=(replay['strictInvocation'] or '-DwarningAsError=true' in declared):return False
        actualroot=node['source'].resolve()
        for _ in module.split('.'):actualroot=actualroot.parent
        return receipt.get('cwd')==str(actualroot)
    except (OSError,ValueError,KeyError,TypeError):return False

def validate_source_replay_closure(nodes,strict_roots=()):
    """Collector gate: validate every affected module, including inherited ones."""
    affected=configure_source_replay(nodes);strict=set(strict_roots);visited=set();rows=[]
    def visit(m):
        if m not in affected or m in visited:return
        for d in nodes[m]['imports']:visit(d)
        if not local_receipt_current(m,nodes[m],m in strict):
            raise ValueError('Current transitive source replay is missing: '+m)
        receipt=RECEIPTS/(m+'.json');data=json.loads(receipt.read_text())
        rows.append({'module':m,'receipt':str(receipt),'receipt_sha256':sha(receipt),
                     'certificate':data['sourceReplay']['after']})
        visited.add(m)
    for m in sorted(affected):visit(m)
    return {'schema':SOURCE_REPLAY_SCHEMA,'policy_sha256':sha(SOURCE_REPLAY_POLICY),
            'affected_count':len(affected),'validated':rows}

def outputs(out):
    return [out, pathlib.Path(str(out)+'.private'),pathlib.Path(str(out)+'.server'),out.with_suffix('.ir'),out.with_suffix('.ilean'),out.with_suffix('.ir.sig')]

def points_into_private_outputs(path):
    """Reject reverse producer links before replacing any private candidate."""
    try:resolved=path.resolve(strict=True)
    except (OSError,RuntimeError):return True
    return any(resolved==root or root in resolved.parents for root in PRIVATE_OUTPUT_ROOTS)

def effective_output(module,out):
    if out.exists():return out
    if module.startswith(('JainFirst','TauCeti')):return out
    rel=pathlib.Path(*module.split('.')).with_suffix('.olean')
    for shared in SHARED_BUILDS:
        candidate=shared/rel
        if all(p.exists() for p in outputs(candidate)):return candidate
    return out

def link_shared_external():
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return 0


def snapshot(node):
    paths=[node['source']]+CONFIGS
    for m in node['imports']:
        src,out,_=locate(m)
        if src is not None:
            out=effective_output(m,out)
            paths += [src] + [p for p in outputs(out) if p.exists()]
    return {str(p):sha(p) for p in paths}

_CI_EXTERNAL_INVENTORY = None

def pinned_external(module,node):
    """Accept only this run's exact pinned public-cache bootstrap inventory."""
    global _CI_EXTERNAL_INVENTORY
    if source_replay_required(module) or node['root']==REPO:return False
    try:
        if _CI_EXTERNAL_INVENTORY is None:
            provenance=json.loads((BASE/'build/ci-bootstrap/provenance.json').read_text())
            path=BASE/'build/ci-bootstrap/external-artifacts.json'
            if provenance.get('status')!='ready' or sha(path)!=provenance['external_artifact_inventory_sha256']:return False
            _CI_EXTERNAL_INVENTORY=json.loads(path.read_text())
        row=_CI_EXTERNAL_INVENTORY[module]
        if sha(node['source'])!=row['source_sha256']:return False
        return all(p.is_file() and not p.is_symlink() and
                   row['artifacts'][suffix]['path']==str(p) and
                   row['artifacts'][suffix]['sha256']==sha(p)
                   for suffix,p in zip(('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig'),outputs(node['output'])))
    except (OSError,ValueError,KeyError):return False


def local_receipt_current(module,node,strict):
    """Require exact inputs AND outputs. Call only once all dependencies are valid."""
    p=RECEIPTS/(module+'.json')
    if not p.exists():return False
    try:
        q=json.loads(p.read_text())
        if q.get('exit_code')!=0 or not q.get('stable'):return False
        if strict and not q.get('warningAsError'):return False
        if not source_replay_receipt_current(module,node,q):return False
        if q.get('source_and_imports_before')!=q.get('source_and_imports_after'):return False
        if q.get('source_and_imports_after')!=snapshot(node):return False
        artifacts=outputs(node['output'])
        if not all(p.exists() for p in artifacts):return False
        if q.get('artifacts')!={str(p):sha(p) for p in artifacts}:return False
        if q.get('compilerDistribution',{}).get('lean_binary_sha256',COMPILER_SHA)!=COMPILER_SHA:return False
        if 'compilerDistribution' not in q and q.get('command',[None])[0]!=str(LEAN):return False
        if node['root']==REPO:
            # Same-source cache generations still require the exact current
            # compiler recipe; a valid hash inventory alone is insufficient.
            if not isinstance(q.get('warningAsError'),bool):return False
            expected=[str(LEAN),'-j1','-M'+str(module_memory_mib(module))]+package_options(module,node)
            if q['warningAsError']:expected+=['-DwarningAsError=true']
            expected+=['-o',str(node['output']),'-i',str(node['output'].with_suffix('.ilean')),str(node['source'])]
            if q.get('command')!=expected or q.get('cwd')!=str(REPO):return False
        if node['root']!=REPO:
            if q.get('packageOptions')!=package_options(module,node):return False
            if q.get('packageConfiguration')!=package_configuration(node):return False
        if q.get('verificationKind')=='exact-input-shared-project-reuse':
            producer=pathlib.Path(q['producerCopy'])
            if sha(producer)!=q['producerReceiptSHA256']:return False
            log=REUSED/(module+'.producer.log')
            if sha(log)!=q['producerLogSHA256']:return False
        elif sha(LOGS/(module+'.log'))!=q.get('log_sha256'):return False
        return True
    except (OSError,ValueError,KeyError):return False

def try_shared_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def shared_active(module):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def try_boundary_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def memory_available_mib():
    for line in pathlib.Path('/proc/meminfo').read_text().splitlines():
        if line.startswith('MemAvailable:'):return int(line.split()[1])//1024
    return 0

def canonical_direct_inputs(module,node,local):
    """Exact canonical names used by the rigid-count producer's fresh receipts."""
    expected={'source:'+module:local[str(node['source'])]}
    expected.update({'config:'+p.name:local[str(p)] for p in CONFIGS})
    suffixes=['.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig']
    for dependency in node['imports']:
        src,out,_=locate(dependency)
        if src is None:continue
        expected['source:'+dependency]=local[str(src)]
        for suffix,p in zip(suffixes,outputs(effective_output(dependency,out))):
            expected['artifact:'+dependency+suffix]=local[str(p)]
    return expected

def try_rigid_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def build_one(module,node,strict):
    src,out,root=node['source'],node['output'],node['root']
    out.parent.mkdir(parents=True,exist_ok=True)
    source_replay=source_replay_required(module)
    # A focused check may bypass run(); it must not compile against an affected
    # dependency whose own current source replay has not actually completed.
    if source_replay:
        for dependency in node['imports']:
            if dependency not in _SOURCE_REPLAY_AFFECTED:continue
            owned=dependency in OWNED_ROOT_RESOURCE_MODULES
            if not local_receipt_current(dependency,_SOURCE_REPLAY_NODES[dependency],owned):
                return False,'Current source replay of dependency is required first: '+dependency
    if local_receipt_current(module,node,strict):return True,''
    if not strict and try_shared_project(module,node):return True,''
    if not strict and try_boundary_project(module,node):return True,''
    if not strict and try_rigid_project(module,node):return True,''
    # External artifacts can arrive from the pinned public cache while we wait.
    if not strict and pinned_external(module,node):
        return True,''
    # Never compile through an artifact symlink into another checkout.
    for p in outputs(out):
        if p.exists() or p.is_symlink():p.unlink()
    replay_before=transitive_source_certificate(module) if source_replay else None
    before=snapshot(node)
    memory=module_memory_mib(module)
    declared_options=package_options(module,node)
    declared_configuration=package_configuration(node)
    command=[str(LEAN),'-j1','-M'+str(memory)]+declared_options
    if strict:command+=['-DwarningAsError=true']
    command += ['-o',str(out),'-i',str(out.with_suffix('.ilean')),str(src)]
    start=time.monotonic();started_unix=time.time()
    actualroot=src.resolve()
    for _ in module.split('.'): actualroot=actualroot.parent
    result=subprocess.run(command,cwd=actualroot,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    archive_receipt(module)
    (LOGS/(module+'.log')).write_bytes(result.stdout)
    after=snapshot(node)
    replay_after=transitive_source_certificate(module) if source_replay else None
    receipt={'module':module,'command':command,'cwd':str(actualroot),'source_and_imports_before':before,'source_and_imports_after':after,'stable':before==after and declared_configuration==package_configuration(node),'exit_code':result.returncode,'seconds':round(time.monotonic()-start,3),'warningAsError':strict or '-DwarningAsError=true' in declared_options,'packageOptions':declared_options,'packageConfiguration':declared_configuration,'artifacts':{str(p):sha(p) for p in outputs(out) if p.exists()},'all_six_artifacts':all(p.exists() for p in outputs(out)),'log_sha256':hashlib.sha256(result.stdout).hexdigest(),'compilerDistribution':{'release':'v4.36.0','lean_binary_sha256':COMPILER_SHA}}
    receipt['ciExecution']={k:os.environ.get(k) for k in ['GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA']}
    receipt['ciExecution'].update(started_unix_time=started_unix,finished_unix_time=time.time())
    if source_replay:
        receipt['sourceReplay']={'kind':'fresh-compiler','strictInvocation':strict,
                                 'before':replay_before,'after':replay_after,
                                 'started_unix_time':started_unix,'finished_unix_time':time.time()}
        receipt['stable']=receipt['stable'] and replay_before==replay_after
    (RECEIPTS/(module+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    if result.returncode or not receipt['stable'] or not receipt['all_six_artifacts']:
        return False,result.stdout.decode(errors='replace')[-16000:]
    return True,''

def run(targets,jobs,strict_roots,plan=False):
    initial_memory_available=memory_available_mib()
    normal_slot_ceiling=min(jobs,max(0,(initial_memory_available-2048)//4096))
    if not plan and normal_slot_ceiling==0:
        raise RuntimeError('Need at least 6144 MiB available for one bounded normal compiler')
    nodes=closure(targets)
    configure_source_replay(nodes)
    (BASE/'build/current-closure.json').write_text(json.dumps({m:{k:str(v) if isinstance(v,pathlib.Path) else v for k,v in n.items()} for m,n in nodes.items()},indent=2)+'\n')
    if plan:
        data={m:{k:str(v) if isinstance(v,pathlib.Path) else v for k,v in n.items()} for m,n in nodes.items()}
        (BASE/'build/closure.json').write_text(json.dumps(data,indent=2)+'\n')
        cache=[m for m,n in nodes.items() if not (m.startswith('JainFirst.') or m=='JainFirst' or m.startswith('TauCeti.'))]
        (BASE/'build/mathlib-cache-targets.txt').write_text('\n'.join(cache)+'\n')
        print(f'{len(nodes)} closure modules, {len(cache)} cache targets',flush=True)
        return 0
    linked=link_shared_external()
    print(f'Linked {linked} immutable pinned external cache artifacts',flush=True)
    done=set(); pending=set(nodes); running={}; failed=False
    visited=set()
    def validate_cached(m):
        if m not in nodes:return True
        if m in visited:return m in done
        visited.add(m)
        # Dependencies must be valid first. Changed-source descendants additionally
        # require a fresh recursive source certificate even when output bytes match.
        deps=[validate_cached(d) for d in nodes[m]['imports']]
        if all(deps) and (pinned_external(m,nodes[m]) or local_receipt_current(m,nodes[m],m in strict_roots)):
            done.add(m)
        return m in done
    for m in nodes:validate_cached(m)
    pending-=done
    def ancestors(m,seen=None):
        if seen is None:seen=set()
        if m not in nodes or m in seen:return seen
        seen.add(m)
        for d in nodes[m]['imports']:ancestors(d,seen)
        return seen
    target_order=sorted(targets,key=lambda t:sum(m in pending and m.startswith('JainFirst.') for m in ancestors(t)))
    rank={}
    for k,target in enumerate(target_order):
        for m in ancestors(target):rank.setdefault(m,k)
    def priority(m):return (rank.get(m,len(targets)),m)
    def job_limit():
        available=memory_available_mib()
        capacity=max(0,min(jobs,normal_slot_ceiling)-(1 if (BASE/'build/PROBE_RESERVE').exists() else 0))
        if any(m in ISOLATED_MODULES for m in running.values()):capacity=min(capacity,1)
        # Bound each additional normal admission by its full 4096 MiB cap,
        # leaving 2048 MiB for the runner and other processes.
        additional=max(0,(available-2048)//4096)
        return min(capacity,len(running)+additional)
    def checkpoint():
        summary={'targets':targets,'target_priority':target_order,'total':len(nodes),'done':len(done),'pending':len(pending),'running':sorted(running.values()),'pending_by_namespace':dict(__import__('collections').Counter(m.split('.')[0] for m in pending)),'strict_roots_done':sorted(set(strict_roots)&done),'source_replay_required':sorted(_SOURCE_REPLAY_AFFECTED),'source_replay_done':sorted(_SOURCE_REPLAY_AFFECTED&done),'jobs':jobs,'normal_slot_ceiling':normal_slot_ceiling,'initial_memory_available_mib':initial_memory_available,'active_job_limit':job_limit(),'memory_available_mib':memory_available_mib(),'probe_slot_reserved':(BASE/'build/PROBE_RESERVE').exists(),'failed':failed,'unix_time':time.time()}
        tmp=BASE/'build/replay-status.json.tmp';tmp.write_text(json.dumps(summary,indent=2)+'\n');tmp.replace(BASE/'build/replay-status.json')
    print(f'Build {len(pending)} modules; reuse {len(done)} cached modules; jobs {jobs}',flush=True)
    print('Target priority: '+', '.join(target_order),flush=True)
    last_cache_check=time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            if time.monotonic()-last_cache_check > 30:
                # Only link files of pending modules; active compilers retain private outputs.
                active=set(running.values())
                cached=[]
                for m in sorted(pending):
                    if m.startswith('JainFirst') or m in active or source_replay_required(m):continue
                    n=nodes[m];rel=pathlib.Path(*m.split('.')).with_suffix('.olean')
                    for shared in SHARED_BUILDS:
                        cand=shared/rel
                        if all(p.exists() for p in outputs(cand)):
                            for src,dst in zip(outputs(cand),outputs(n['output'])):
                                if not dst.exists() and not dst.is_symlink():
                                    dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src)
                            if pinned_external(m,n) and all(d not in nodes or d in done for d in n['imports']):cached.append(m)
                            break
                done.update(cached);pending.difference_update(cached)
                if cached:print(f'New pinned public-cache hits: {len(cached)}; {len(pending)} pending',flush=True)
                last_cache_check=time.monotonic()
            if (BASE/'build/STOP').exists():
                failed=True;pending.clear()
            if not failed:
                all_ready=sorted((m for m in pending if all(d not in nodes or d in done for d in nodes[m]['imports'])),key=priority)
                ready=[m for m in all_ready if m in strict_roots or not shared_active(m)]
                while ready and len(running)<job_limit():
                    # A known heavy module waits for existing workers to drain,
                    # and runs alone. Never interrupt an active compiler.
                    if ready[0] in ISOLATED_MODULES and running:break
                    if ready[0] in ISOLATED_MODULES:
                        required=module_memory_mib(ready[0])+2048
                        if memory_available_mib()<required:
                            print('Insufficient available memory for isolated '+ready[0]+': need '+str(required)+' MiB',flush=True)
                            failed=True;break
                    m=ready.pop(0);pending.remove(m)
                    running[pool.submit(build_one,m,nodes[m],m in strict_roots)]=m
            checkpoint()
            if not running:
                if pending:
                    if not failed and all_ready:time.sleep(.5);continue
                    print('Blocked:',sorted(pending)[:10],flush=True);return 1
                break
            completed,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in completed:
                m=running.pop(future)
                try:ok,msg=future.result()
                except Exception as e:ok,msg=False,repr(e)
                if ok:
                    done.add(m)
                    print(f'[{len(done)}/{len(nodes)}] {m}',flush=True)
                else:
                    print(f'FAILED {m}\n{msg}',flush=True);failed=True
            checkpoint()
            if failed and not running:return 1
    return int(failed)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('targets',nargs='*');p.add_argument('--jobs',type=int,default=3);p.add_argument('--plan',action='store_true');p.add_argument('--strict',action='store_true');p.add_argument('--env',action='store_true');p.add_argument('--cache',action='store_true');a=p.parse_args()
    if a.env:print(json.dumps({k:ENV[k] for k in ['PATH','LEAN_PATH','LEAN_SRC_PATH','MATHLIB_CACHE_DIR']},indent=2));sys.exit(0)
    if a.cache:
        cmd=[str(LEAN),'--run',str(ROOTS[PACKAGES.index('mathlib')+1]/'Cache/Main.lean'),'get']+a.targets
        sys.exit(subprocess.run(cmd,cwd=REPO,env=ENV).returncode)
    sys.exit(run(a.targets,a.jobs,set(a.targets) if a.strict else set(),a.plan))
