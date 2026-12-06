#!/usr/bin/env python3
"""Private-output Lean closure builder; never mutates shared source roots."""
import argparse, concurrent.futures, fcntl, hashlib, json, os, pathlib, re, subprocess, sys, time

# CI-only port: preserve local logical paths, but never execute on the shared host.
if (os.environ.get('GITHUB_ACTIONS') != 'true' or
        os.environ.get('RUNNER_ENVIRONMENT') != 'github-hosted' or
        os.environ.get('RUNNER_OS') != 'Linux' or
        os.environ.get('GITHUB_REPOSITORY') != 'gexahedron/unit-vector-flows-lean' or
        os.environ.get('GITHUB_EVENT_NAME') != 'pull_request' or
        os.environ.get('GITHUB_HEAD_REF') != 'codex/cylindrical-native-zero-verification-20261206-8cfe' or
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
    'JainFirst.Floer.ConfinedMapEnergy',
    'JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness',
    'JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned',
    'JainFirst.Pairwise.NativeCylindricalIsolatedIndex',
    'JainFirst.Pairwise.NativeCylindricalIsolatedIndexAudit',
    'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
    'JainFirst.Pairwise.NativeCylindricalZeroEnergy',
    'JainFirst.Pairwise.NativeCylindricalZeroEnergyReference',
    'JainFirst.Pairwise.NativeCylindricalZeroGeometry',
    'JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients',
    'JainFirst.Pairwise.NativeCylindricalZeroRecovery',
    'JainFirst.Pairwise.NativeCylindricalZeroRegularity',
    'JainFirst.Pairwise.NativeCylindricalZeroSelected'})
# Precautionary profile of 643 inherited project modules: the reviewed 526
# unfinished modules at checkpoint 47650057083, plus 117 newly required by the
# same-selection retained-member energy-index import with no receipt there.
# Only two had observed 4096 MiB failures; missing receipts are not called failures.
# The 45 additional matching-source 4096 recipes and every prior success keep
# their original budget. All previously selected 526 retain their 10000 recipe.
# Sorted compact JSON list plus newline SHA256:
# a1ca38c57f3eb247618fe0f4d0fc022589f4d8e11f2fcfd51f2280568b66bccf
PENDING_INHERITED_RESOURCE_SOURCE='11248a73024068183c228d8436dbe1ff88c0328b'
PENDING_INHERITED_RESOURCE_MODULES=frozenset({
    'JainFirst.ChosenSquareWeights',
    'JainFirst.DeterminantSquareMap',
    'JainFirst.DeterminantSquareMapRay',
    'JainFirst.DiscLinearizationTriangle',
    'JainFirst.DiscLinearizationTrine',
    'JainFirst.EmbeddedStripChartBound',
    'JainFirst.EquatorDiscRegularity',
    'JainFirst.EquatorTorusDeterminantMaslov',
    'JainFirst.EquatorTorusHemisphereFrame',
    'JainFirst.EquatorTorusTangentCharts',
    'JainFirst.FinitePuncturePatching',
    'JainFirst.Floer.CompactFamilyHamiltonianBounds',
    'JainFirst.Floer.CompactFamilyTameBounds',
    'JainFirst.Floer.GraphStageDiscClass',
    'JainFirst.Floer.GraphStageDiscEnergy',
    'JainFirst.Floer.GraphStageDiscGeometry',
    'JainFirst.Floer.GraphStageDiscProjection',
    'JainFirst.Floer.GraphStageDiscSupport',
    'JainFirst.Floer.GraphVertexDiscClass',
    'JainFirst.Floer.GraphVertexDiscEvaluation',
    'JainFirst.Floer.GraphVertexDiscMarked',
    'JainFirst.Floer.NativeStripPersistentProfile',
    'JainFirst.Floer.NativeStripSelectedCuts',
    'JainFirst.Floer.NativeStripSelectedProfiles',
    'JainFirst.Floer.PlanarGraphContinuation',
    'JainFirst.Floer.PolygonCapExtension',
    'JainFirst.Floer.PolygonClassOrientation',
    'JainFirst.Floer.PolygonWinding',
    'JainFirst.Floer.ScaledStripConfinement',
    'JainFirst.Floer.ScaledStripData',
    'JainFirst.Floer.StripConvergentConfinement',
    'JainFirst.Floer.StripIndependentEnds',
    'JainFirst.Floer.StripNeckConnectedConfinement',
    'JainFirst.Floer.StripUniformConfinement',
    'JainFirst.Floer.StripVaryingConfinement',
    'JainFirst.Floer.V2.TriangleSweep',
    'JainFirst.Floer.V4.Cards.Algebra2CountDifferential',
    'JainFirst.Floer.V4.Cards.Algebra2CountEquations',
    'JainFirst.Floer.V4.Cards.Algebra2CountEvaluation',
    'JainFirst.Floer.V4.Cards.Algebra2SourceCoefficients',
    'JainFirst.Floer.V4.Cards.Algebra3PullbackCounts',
    'JainFirst.Floer.V4.Cards.Algebra3RootWiring',
    'JainFirst.Floer.V4.Cards.Algebra3SourceFunctor',
    'JainFirst.Floer.V4.Cards.AlgebraFunctorCounts',
    'JainFirst.Floer.V4.Cards.AlgebraFunctorEquations',
    'JainFirst.Floer.V4.Cards.AlgebraFunctorHonest',
    'JainFirst.Floer.V4.Cards.AlgebraFunctorMatrices',
    'JainFirst.Floer.V4.Cards.PotentialArea',
    'JainFirst.Floer.V4.Cards.PotentialSupport',
    'JainFirst.Floer.V4.Cards.PotentialVertex',
    'JainFirst.Floer.V4.Cards.PotentialVertexGeometry',
    'JainFirst.Floer.V4.Cards.PotentialVertexModuli',
    'JainFirst.Floer.V4.Cards.PotentialVertexProduct',
    'JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion',
    'JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints',
    'JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints',
    'JainFirst.Floer.V4.PairExistence.SphereProductComplexRegrouping',
    'JainFirst.Floer.V4.PairExistence.SphereProductComplexRotation',
    'JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1',
    'JainFirst.Floer.V4.PairExistence.SphereTripleDeterminantReference',
    'JainFirst.Floer.V4.PairExistence.StripAmbientStabilization',
    'JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1',
    'JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd',
    'JainFirst.Floer.V5.Native.Compactness2Necks',
    'JainFirst.Floer.V5.Native.CompactnessCorners',
    'JainFirst.Floer.V5.Native.CompactnessEnergy',
    'JainFirst.Floer.V5_1.Energy',
    'JainFirst.Floer.V5_1.Native',
    'JainFirst.Floer.V5_1.PinnedNorms',
    'JainFirst.Floer.V5_1.Regularity',
    'JainFirst.FramedSquareThomWinding',
    'JainFirst.GluingSpliceGapComparison',
    'JainFirst.GraphNativeStripPrincipalLevel',
    'JainFirst.HamiltonianBoundaryBubbleWitness',
    'JainFirst.HamiltonianBoundaryFlowJets',
    'JainFirst.HamiltonianBubbleTransport',
    'JainFirst.HamiltonianFirstBubbleData',
    'JainFirst.HamiltonianStripNoNeck',
    'JainFirst.HomogeneousStripClosedLimit',
    'JainFirst.HomogeneousStripCompactMass',
    'JainFirst.HomogeneousStripEdgeJets',
    'JainFirst.HomogeneousStripFilledLimit',
    'JainFirst.HomogeneousStripInteriorJets',
    'JainFirst.HomogeneousStripLimitEquation',
    'JainFirst.HomogeneousStripLimitMass',
    'JainFirst.J0ActionCharts',
    'JainFirst.J0ActionFields',
    'JainFirst.J0ActionResidue',
    'JainFirst.J0DiscStabilizer',
    'JainFirst.J0FixedDiscCompactness',
    'JainFirst.J0MarkedCompactness',
    'JainFirst.J0MarkedSourceSlice',
    'JainFirst.J0ProductDiscs',
    'JainFirst.J0TriangleComparisonConstruction',
    'JainFirst.J0TriangleDiscCompactness',
    'JainFirst.J0TriangleFiniteReduction',
    'JainFirst.J0TriangleFiniteness',
    'JainFirst.J0TriangleIntersections',
    'JainFirst.J0TriangleMarkedIsolation',
    'JainFirst.J0TriangleProjectiveIsolation',
    'JainFirst.J0TriangleSphereArea',
    'JainFirst.J0TriangleTameness',
    'JainFirst.J0VertexEdgePotentials',
    'JainFirst.LabelledSquareDenseMaslovEvaluation',
    'JainFirst.LabelledSquareMaslovEvaluation',
    'JainFirst.LabelledSquareSectionMaps',
    'JainFirst.Native.BlockC2Area',
    'JainFirst.Native.BlockC2AreaAtlas',
    'JainFirst.Native.BlockC2ClassArea',
    'JainFirst.Native.BlockC2ClassNaturality',
    'JainFirst.Native.BlockC2EulerComplex',
    'JainFirst.Native.BlockC2EulerNumber',
    'JainFirst.Native.BlockC2EulerTangent',
    'JainFirst.Native.BlockC2FieldLinearization',
    'JainFirst.Native.BlockC2LowerArea',
    'JainFirst.Native.BlockC2OrientationCharts',
    'JainFirst.Native.BlockC2RelativeLinearity',
    'JainFirst.Native.BlockC2SectionLinearization',
    'JainFirst.Native.BlockC2SphereChern',
    'JainFirst.Native.BlockC2SphereDegree',
    'JainFirst.Native.BlockC2StripGap',
    'JainFirst.Native.BlockC2UpperArea',
    'JainFirst.Native.BlockCSpheres',
    'JainFirst.Native.BlockClosedDeterminantMaslov',
    'JainFirst.Native.BlockComplexRotation',
    'JainFirst.Native.BlockComplexTangentRegrouping',
    'JainFirst.Native.BlockDeterminantMaslov',
    'JainFirst.Native.BlockF2Spectral',
    'JainFirst.Native.BlockF3AreaRestrictions',
    'JainFirst.Native.BlockF3Data',
    'JainFirst.Native.BlockF3Maslov',
    'JainFirst.Native.BlockFWeights',
    'JainFirst.Native.BlockG2Classes',
    'JainFirst.Native.BlockG2Defect',
    'JainFirst.Native.BlockG2ErrorLp',
    'JainFirst.Native.BlockG2NativeError',
    'JainFirst.Native.BlockG2Preglue',
    'JainFirst.Native.BlockG2Residual',
    'JainFirst.Native.BlockG2Translation',
    'JainFirst.Native.BlockGDiscCoordinates',
    'JainFirst.Native.BlockGPointwise',
    'JainFirst.Native.BlockLabelledDeterminant',
    'JainFirst.Native.BlockLowerComplexTangentRotation',
    'JainFirst.Native.BlockLowerDeterminantMaslov',
    'JainFirst.Native.BlockLowerDeterminantRestriction',
    'JainFirst.Native.BlockLowerHemisphereCoordinates',
    'JainFirst.Native.BlockTangentDeterminant',
    'JainFirst.Native.BlockTangentDeterminantSections',
    'JainFirst.Native.BlockUpperDeterminantMaslov',
    'JainFirst.Native.BlockUpperDeterminantRestriction',
    'JainFirst.Native.RelativeAreaFiniteSum',
    'JainFirst.Native.SliceCornerBubbles',
    'JainFirst.Native.SliceTorusBubbles',
    'JainFirst.Native.SliceTorusWeights',
    'JainFirst.Native.SliceTriangleCounts',
    'JainFirst.Native.StripAnalysis.StationaryDirectionalStrip',
    'JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex',
    'JainFirst.Native.StripAnalysis.StripEuclideanConjugateEndIndex',
    'JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex',
    'JainFirst.Native.StripAnalysis.StripEuclideanUniformGaugeFrameIndex',
    'JainFirst.Native.StripAnalysis.StripPlaneProjectionTails',
    'JainFirst.Native.StripAnalysis.StripPlateauPlaneFrame',
    'JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame',
    'JainFirst.Native.StripAnalysis.StripProjectorLimit',
    'JainFirst.Native.StripAnalysis.StripSmallWeightInverse',
    'JainFirst.Native.StripAnalysis.StripSourceTranslation',
    'JainFirst.Native.StripAnalysis.StripTailModel',
    'JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames',
    'JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryWinding',
    'JainFirst.Native.StripAnalysis.StripUnitaryPairAxialIndex',
    'JainFirst.Native.StripAnalysis.TailC1Composition',
    'JainFirst.Native.StripAnalysis.TailC1Product',
    'JainFirst.Native.StripAnalysis.TailChartReadout',
    'JainFirst.Native.TrineDiscEvaluationHomeomorph',
    'JainFirst.NativeInterface.V2.Boundary',
    'JainFirst.NativeInterface.V2.Decorated',
    'JainFirst.NativeInterface.V2.DiscEndpoints',
    'JainFirst.NativeStripBoundaryFilling',
    'JainFirst.NativeStripChartGradient',
    'JainFirst.NativeStripClosedEdgeFilling',
    'JainFirst.NativeStripGlobalConfinement',
    'JainFirst.NativeStripGraphMap',
    'JainFirst.NativeStripGraphWithin',
    'JainFirst.NativeStripInteriorFilling',
    'JainFirst.NativeStripLimitChords',
    'JainFirst.NativeStripLimitRealization',
    'JainFirst.NativeStripLocallySmallNeck',
    'JainFirst.NativeStripMovingNeck',
    'JainFirst.NativeStripNeckMatching',
    'JainFirst.NativeStripNoNeckAction',
    'JainFirst.NativeStripOrderedWindows',
    'JainFirst.NativeStripPositiveProfile',
    'JainFirst.NativeStripPrincipalLevel',
    'JainFirst.NativeStripProfileCore',
    'JainFirst.NativeStripSeparatedWindows',
    'JainFirst.NativeStripShiftDerivative',
    'JainFirst.NativeStripShiftMass',
    'JainFirst.NativeStripSliceWidth',
    'JainFirst.NativeStripSmallWindowCollapse',
    'JainFirst.NativeStripStationaryMass',
    'JainFirst.NativeStripTimeCompactification',
    'JainFirst.OnePointRealAxis',
    'JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement',
    'JainFirst.Pairwise.ClockedSquareCoefficientGauge',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualExponentialJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualKernelCertificate',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualTailJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation',
    'JainFirst.Pairwise.CobordismFixedBoundaryBetweenEnds',
    'JainFirst.Pairwise.CobordismFixedBoundaryCayleyBaseField',
    'JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol',
    'JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonEndEnergy',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonEndJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyFamily',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactHilbertFamily',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactHomotopy',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactImageRegular',
    'JainFirst.Pairwise.CobordismFixedBoundaryCompactPrincipal',
    'JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit',
    'JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates',
    'JainFirst.Pairwise.CobordismFixedBoundaryEndEnergy',
    'JainFirst.Pairwise.CobordismFixedBoundaryEnergyToFirstJet',
    'JainFirst.Pairwise.CobordismFixedBoundaryFiniteEndRate',
    'JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile',
    'JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryFreeRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryGlobalCoefficients',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyFromBase',
    'JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyOnFreeRegion',
    'JainFirst.Pairwise.CobordismFixedBoundaryLimitResidual',
    'JainFirst.Pairwise.CobordismFixedBoundaryLocalMeanValue',
    'JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparison',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd',
    'JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEndInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles',
    'JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryPlanarFreeVisit',
    'JainFirst.Pairwise.CobordismFixedBoundaryPlanarFreeVisitActual',
    'JainFirst.Pairwise.CobordismFixedBoundaryReweightSection',
    'JainFirst.Pairwise.CobordismFixedBoundaryStripMeanValue',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFredholmWeights',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndLocalPatch',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndParametrix',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference',
    'JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice',
    'JainFirst.Pairwise.CobordismFixedBoundaryTraceAngularGauge',
    'JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentAlignment',
    'JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentDecay',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformChartJets',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformFirstJet',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm',
    'JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice',
    'JainFirst.Pairwise.ConstantComplexPlaneExtension',
    'JainFirst.Pairwise.ConstantDeterminantPlaneComparison',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachment',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining',
    'JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper',
    'JainFirst.Pairwise.CylindricalGraphFredholmEnds',
    'JainFirst.Pairwise.CylindricalGraphFredholmTangents',
    'JainFirst.Pairwise.CylindricalGraphFredholmTransversality',
    'JainFirst.Pairwise.EdgeShearMonotone',
    'JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison',
    'JainFirst.Pairwise.GenericCirculation',
    'JainFirst.Pairwise.GenericGraphCirculation',
    'JainFirst.Pairwise.GraphEndpoint',
    'JainFirst.Pairwise.GraphStageDiscDegrees',
    'JainFirst.Pairwise.GraphStageNativeMaslov',
    'JainFirst.Pairwise.GraphVertexNativeMaslov',
    'JainFirst.Pairwise.GraphVertexRoundDiscPotential',
    'JainFirst.Pairwise.GraphVertexRoundPotential',
    'JainFirst.Pairwise.GraphVertexRoundWeights',
    'JainFirst.Pairwise.HamiltonianCoefficientGauge',
    'JainFirst.Pairwise.HamiltonianImageStripCarriers',
    'JainFirst.Pairwise.HamiltonianImageStripMaps',
    'JainFirst.Pairwise.HamiltonianImageStripWeights',
    'JainFirst.Pairwise.HomeomorphCoefficientTransport',
    'JainFirst.Pairwise.MixedStageCobordismDiscClassDifference',
    'JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame',
    'JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantGauge',
    'JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase',
    'JainFirst.Pairwise.MixedStageCobordismRelativeFramedLoop',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors',
    'JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual',
    'JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedActualInverse',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedQuotient',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSectionZero',
    'JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians',
    'JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm',
    'JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation',
    'JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex',
    'JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex',
    'JainFirst.Pairwise.MixedStageDiscClassDifference',
    'JainFirst.Pairwise.MixedStageEndWeights',
    'JainFirst.Pairwise.MixedStageFinalFrameEndCharts',
    'JainFirst.Pairwise.MixedStageMaslovSections',
    'JainFirst.Pairwise.MixedStageRoundData',
    'JainFirst.Pairwise.MixedStageStageMaslovDegree',
    'JainFirst.Pairwise.MixedStageVertexMaslovDegree',
    'JainFirst.Pairwise.NativeContinuationConfinement',
    'JainFirst.Pairwise.NativeCylindricalActualEndCounts',
    'JainFirst.Pairwise.NativeCylindricalActualEndGeometry',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleFamily',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleReadback',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleRegion',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleVisits',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleWindow',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily',
    'JainFirst.Pairwise.NativeCylindricalAdmissibleWindowGeometry',
    'JainFirst.Pairwise.NativeCylindricalAlignedChords',
    'JainFirst.Pairwise.NativeCylindricalAlignedFamily',
    'JainFirst.Pairwise.NativeCylindricalAlignedLower',
    'JainFirst.Pairwise.NativeCylindricalAlignedReadback',
    'JainFirst.Pairwise.NativeCylindricalAlignedReferences',
    'JainFirst.Pairwise.NativeCylindricalAlignedSeed',
    'JainFirst.Pairwise.NativeCylindricalAlignedSplitData',
    'JainFirst.Pairwise.NativeCylindricalAlignedWindow',
    'JainFirst.Pairwise.NativeCylindricalDiagonalActual',
    'JainFirst.Pairwise.NativeCylindricalDiagonalBoundary',
    'JainFirst.Pairwise.NativeCylindricalDiagonalCounts',
    'JainFirst.Pairwise.NativeCylindricalDiagonalExclusion',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreActual',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreCounts',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips',
    'JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights',
    'JainFirst.Pairwise.NativeCylindricalDiagonalGeometry',
    'JainFirst.Pairwise.NativeCylindricalDiagonalRigidity',
    'JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData',
    'JainFirst.Pairwise.NativeCylindricalEndPlateaux',
    'JainFirst.Pairwise.NativeCylindricalEndReferenceData',
    'JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences',
    'JainFirst.Pairwise.NativeCylindricalEndsLagrangian',
    'JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage',
    'JainFirst.Pairwise.NativeCylindricalEndsSpectral',
    'JainFirst.Pairwise.NativeCylindricalFactorAbsolute',
    'JainFirst.Pairwise.NativeCylindricalFactorContracts',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse',
    'JainFirst.Pairwise.NativeCylindricalFactorCoordinates',
    'JainFirst.Pairwise.NativeCylindricalFactorDiscArea',
    'JainFirst.Pairwise.NativeCylindricalFactorLower',
    'JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorLowerTopology',
    'JainFirst.Pairwise.NativeCylindricalFactorPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemaining',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingArea',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents',
    'JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding',
    'JainFirst.Pairwise.NativeCylindricalFactorTransport',
    'JainFirst.Pairwise.NativeCylindricalFactorTrine',
    'JainFirst.Pairwise.NativeCylindricalFactorWinding',
    'JainFirst.Pairwise.NativeCylindricalGraphChords',
    'JainFirst.Pairwise.NativeCylindricalGraphEnds',
    'JainFirst.Pairwise.NativeCylindricalGraphFiniteChords',
    'JainFirst.Pairwise.NativeCylindricalGraphIncoming',
    'JainFirst.Pairwise.NativeCylindricalGraphMaps',
    'JainFirst.Pairwise.NativeCylindricalGraphModuli',
    'JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight',
    'JainFirst.Pairwise.NativeCylindricalGraphStrips',
    'JainFirst.Pairwise.NativeCylindricalGraphSupport',
    'JainFirst.Pairwise.NativeCylindricalGraphWeights',
    'JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData',
    'JainFirst.Pairwise.NativeCylindricalRigidAligned',
    'JainFirst.Pairwise.NativeCylindricalRigidConcentration',
    'JainFirst.Pairwise.NativeCylindricalRigidConvergence',
    'JainFirst.Pairwise.NativeCylindricalRigidFiniteness',
    'JainFirst.Pairwise.NativeCylindricalRigidIsolation',
    'JainFirst.Pairwise.NativeCylindricalRigidNecks',
    'JainFirst.Pairwise.NativeCylindricalRigidProfiles',
    'JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex',
    'JainFirst.Pairwise.NativeCylindricalSelectedSplitData',
    'JainFirst.Pairwise.NativeCylindricalSplitCompact',
    'JainFirst.Pairwise.NativeCylindricalSplitData',
    'JainFirst.Pairwise.NativeCylindricalSplitProjection',
    'JainFirst.Pairwise.NativeCylindricalTestConfiguration',
    'JainFirst.Pairwise.NativeCylindricalTestProfiles',
    'JainFirst.Pairwise.NativeCylindricalTraceBounds',
    'JainFirst.Pairwise.NativeCylindricalTraceCharacters',
    'JainFirst.Pairwise.NativeCylindricalTraceEnds',
    'JainFirst.Pairwise.NativeCylindricalTraceMaslov',
    'JainFirst.Pairwise.NativeCylindricalTraceMonotonicity',
    'JainFirst.Pairwise.NativeCylindricalTraceSphereEnds',
    'JainFirst.Pairwise.NativeFloerConfinement',
    'JainFirst.Pairwise.NativeGraphVertexActualArea',
    'JainFirst.Pairwise.NativeHorizontalConfinement',
    'JainFirst.Pairwise.NativeStageActualArea',
    'JainFirst.Pairwise.NativeStageAreaSupport',
    'JainFirst.Pairwise.NativeStageCommonTorusDegrees',
    'JainFirst.Pairwise.NativeStageCommonTorusDeterminantData',
    'JainFirst.Pairwise.NativeStageCommonTorusGaussRange',
    'JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison',
    'JainFirst.Pairwise.NativeStageCommonTorusTopology',
    'JainFirst.Pairwise.NativeStageDegreeArea',
    'JainFirst.Pairwise.NativeTrinePeriods',
    'JainFirst.Pairwise.NativeVertexAreaSupport',
    'JainFirst.Pairwise.NativeVertexDoubleLift',
    'JainFirst.Pairwise.PlaneHandleCylinders',
    'JainFirst.Pairwise.PlaneHandlePlanarBound',
    'JainFirst.Pairwise.PlaneHandleSmoothing',
    'JainFirst.Pairwise.ScalarHalfChartConvergence',
    'JainFirst.Pairwise.SignedSquareEndpointGauge',
    'JainFirst.Pairwise.SphereEndHamiltonianFlows',
    'JainFirst.Pairwise.SphereEndHamiltonianIdentification',
    'JainFirst.Pairwise.SphereEndHamiltonianTrajectories',
    'JainFirst.Pairwise.SphereEndHeightShear',
    'JainFirst.Pairwise.SphereEndLongitudeGraph',
    'JainFirst.Pairwise.SphereEndRotationHamiltonian',
    'JainFirst.Pairwise.SphereEndShearConfinement',
    'JainFirst.Pairwise.SphereEndShearHamiltonian',
    'JainFirst.Pairwise.SphereEndShearStationary',
    'JainFirst.Pairwise.SphereEndShearVectorField',
    'JainFirst.Pairwise.StageBraneGeometry',
    'JainFirst.Pairwise.StripNativeAreaClass',
    'JainFirst.Pairwise.StripNativeCappedClass',
    'JainFirst.Pairwise.StripNativeLabelledClass',
    'JainFirst.Pairwise.TrineAmbientAntipodal',
    'JainFirst.Pairwise.TrineAmbientBothCircles',
    'JainFirst.Pairwise.TrineAmbientExtension',
    'JainFirst.Pairwise.TrineAmbientLift',
    'JainFirst.Pairwise.TrineArcLabels',
    'JainFirst.Pairwise.TrineArcTube',
    'JainFirst.Pairwise.TrineCompactModelNeighborhood',
    'JainFirst.Pairwise.TrineEndpointFlow',
    'JainFirst.Pairwise.TrineEndpointHessian',
    'JainFirst.Pairwise.TrineEndpointLinearization',
    'JainFirst.Pairwise.TrineGlobalAntipodal',
    'JainFirst.Pairwise.TrineGlobalCoefficients',
    'JainFirst.Pairwise.TrineGlobalConfinement',
    'JainFirst.Pairwise.TrineGlobalControlledFamily',
    'JainFirst.Pairwise.TrineGlobalData',
    'JainFirst.Pairwise.TrineGlobalEmbeddings',
    'JainFirst.Pairwise.TrineGlobalIntersection',
    'JainFirst.Pairwise.TrineGlobalModuli',
    'JainFirst.Pairwise.TrineGlobalStrips',
    'JainFirst.Pairwise.TrineGlobalTransport',
    'JainFirst.Pairwise.TrineHeightChords',
    'JainFirst.Pairwise.TrineLabelManifolds',
    'JainFirst.Pairwise.TrineLocalChordNormal',
    'JainFirst.Pairwise.TrineLocalChordTangential',
    'JainFirst.Pairwise.TrineLocalModelNeighborhood',
    'JainFirst.Pairwise.TrineLocalStripEquation',
    'JainFirst.Pairwise.TrineLocalStripLift',
    'JainFirst.Pairwise.TrineNativeSignedBlockClass',
    'JainFirst.Pairwise.TrineNativeThomChainClass',
    'JainFirst.Pairwise.TrinePairLift',
    'JainFirst.Pairwise.TrinePrescribedArcs',
    'JainFirst.Pairwise.TrineRoundPotential',
    'JainFirst.Pairwise.TrineScaledConfinement',
    'JainFirst.Pairwise.TrineSmallChords',
    'JainFirst.Pairwise.TrineSpatialCappedPhaseClass',
    'JainFirst.Pairwise.TrineSpatialChordDeterminantSection',
    'JainFirst.Pairwise.TrineSpatialRelativeChainThom',
    'JainFirst.PaperFaithful.ClassesCounts',
    'JainFirst.PaperFaithful.ClassesGeometry',
    'JainFirst.PaperFaithful.Coefficients',
    'JainFirst.PaperFaithful.Domains',
    'JainFirst.PaperFaithful.LocalModels',
    'JainFirst.PaperFaithful.LocalSteps',
    'JainFirst.PaperFaithful.OpenReduction',
    'JainFirst.PaperFaithful.Pearl.Evaluation',
    'JainFirst.PaperFaithful.Pearl.FiniteCounts',
    'JainFirst.PaperFaithful.Pearl2.RegularityEvaluation',
    'JainFirst.PaperFaithful.Pearl2.RegularityRepresentative',
    'JainFirst.PaperFaithful.Pearl2.TrineProductCompatibility',
    'JainFirst.PaperFaithful.PearlSteps',
    'JainFirst.PaperFaithful.ReducedConstruction',
    'JainFirst.PaperFaithful.TorusPotentials',
    'JainFirst.PaperFaithful.VertexWeights',
    'JainFirst.SquareBoundaryExtension',
    'JainFirst.SquareBoundaryWinding',
    'JainFirst.SquareDeterminantPhase',
    'JainFirst.SquareDeterminantSection',
    'JainFirst.SquareRelativeClass',
    'JainFirst.SquareThomLift',
    'JainFirst.SquareThomWinding',
    'JainFirst.SquareTrineBackground',
    'JainFirst.StripBubble4ClosedEdge',
    'JainFirst.StripBubbleBoundaryWitness',
    'JainFirst.StripBubbleChartJetBounds',
    'JainFirst.StripBubbleFlowJetTransport',
    'JainFirst.StripCompactnessNeckCuts',
    'JainFirst.StripEscapingWindowMass',
    'JainFirst.StripGluingChartBounds',
    'JainFirst.StripGluingEnds',
    'JainFirst.StripGluingSmooth',
    'JainFirst.StripLevelsActions',
    'JainFirst.StripLevelsCuts',
    'JainFirst.StripLevelsEnergy',
    'JainFirst.StripLevelsGeometric',
    'JainFirst.StripPrismRelativeArea',
    'JainFirst.TiltedTorusNaturality',
    'JainFirst.TrineSphereRestriction',
    'JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryPuncture',
    'JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval',
    'JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps',
    'JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction',
    'JainFirst.Unconditional.CrossBlock.Compactness.CompactMass',
    'JainFirst.Unconditional.CrossBlock.Compactness.Concentration',
    'JainFirst.Unconditional.CrossBlock.Compactness.Cylinder',
    'JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneGap',
    'JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit',
    'JainFirst.Unconditional.CrossBlock.Compactness.Interfaces',
    'JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalBubble',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalDisc',
    'JainFirst.Unconditional.CrossBlock.Compactness.LocalSphere',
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
    'JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements',
    'JainFirst.Unconditional.CylindricalAlignedMembers.Readback',
    'JainFirst.Unconditional.CylindricalEndData.Assembly',
    'JainFirst.Unconditional.CylindricalEndData.FirstLemmas',
    'JainFirst.Unconditional.CylindricalEndData.Interfaces',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily',
    'JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction',
    'JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryAdapted',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChart',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartData',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFreeDensity',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryCorrection',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryDensity',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEuclidean',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryHofer',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryLocal',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryLocalDensity',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided',
    'JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryTransport',
    'JainFirst.Unconditional.Extraction.SmallEnergy.ChartFamily',
    'JainFirst.Unconditional.Extraction.SmallEnergy.ChartFree',
    'JainFirst.Unconditional.Extraction.SmallEnergy.ChartFreeDensity',
    'JainFirst.Unconditional.Extraction.SmallEnergy.ChartTransfer',
    'JainFirst.Unconditional.Extraction.SmallEnergy.EuclideanFamily',
    'JainFirst.Unconditional.Extraction.SmallEnergy.FamilyCalculus',
    'JainFirst.Unconditional.Extraction.SmallEnergy.HalfChartReflect',
    'JainFirst.Unconditional.Extraction.SmallEnergy.InteriorRep',
    'JainFirst.Unconditional.Extraction.SmallEnergy.OneFormShear',
    'JainFirst.Unconditional.Extraction.SmallEnergy.RealFamily',
    'JainFirst.Unconditional.Extraction.SmallEnergy.Reflection',
    'JainFirst.Unconditional.Extraction.SmallEnergy.SelectedBoundary',
    'JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior',
    'JainFirst.Unconditional.Extraction.SmallEnergy.StripAffine',
    'JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts',
    'JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy',
    'JainFirst.Unconditional.PSS.NarySplitChords',
    'JainFirst.Unconditional.PSS.NarySplitCount',
    'JainFirst.Unconditional.PSS.NarySplitIsolated',
    'JainFirst.Unconditional.PSS.NarySplitStrips',
    'JainFirst.Unconditional.PSS.NarySplitVertex',
    'JainFirst.Unconditional.PSS.ProductClass',
    'JainFirst.Unconditional.Polygon.Index.AmbientMaslov',
    'JainFirst.Unconditional.Polygon.Index.GraphMaslov',
    'JainFirst.Unconditional.Polygon.Index.TorusMaslov',
})
# Observed expensive compilations run without a second private worker.
# Each receipt records the memory cap used by its exact compiler command.
ISOLATED_MODULES={'JainFirst.DiscRotatingFredholm',
                  'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
                  'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
                  'JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase',
                  'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
                  'JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel',
                  'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore'} | OWNED_ROOT_RESOURCE_MODULES | PENDING_INHERITED_RESOURCE_MODULES

def module_memory_mib(module):
    if module in OWNED_ROOT_RESOURCE_MODULES or module in PENDING_INHERITED_RESOURCE_MODULES:return 10000
    if module in {'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
                  'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
                  'JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase',
                  'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
                  'JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel',
                  'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore'}:return 10000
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
            owned=dependency.startswith(('JainFirst.Pairwise.NativeBaseStageLimiting',
                                         'JainFirst.Pairwise.NativeAllStageLowDimConservation'))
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
