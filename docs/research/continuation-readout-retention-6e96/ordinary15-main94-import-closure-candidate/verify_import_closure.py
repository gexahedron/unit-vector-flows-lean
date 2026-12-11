#!/usr/bin/env python3
"""Verify the frozen Ordinary15/HALF18 boundary and its exact main94a import closure."""
import hashlib
import json
import re
import subprocess

PROOF = "9079c649d814ab40ba55617a5706a31fef08f791"
MAIN = "94a881902930039e96e6d5ed204459e23ccf530f"
ROOTS = [
    "JainFirst.Analysis.RegionalFiberDifferenceFirstJet",
    "JainFirst.Analysis.RegionalReadoutJets",
    "JainFirst.Analysis.SpatialCoefficientFirstJet",
    "JainFirst.Floer.StripDomain",
    "JainFirst.Floer.V4.Cards.GeneratorsFlow",
    "JainFirst.Floer.V4.PairExistence.CompactFiberDerivative",
    "JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule",
    "JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition",
    "JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm",
    "JainFirst.GraphNativeStripConcentration",
    "JainFirst.Native.BlockF2ClosedCore",
    "JainFirst.Native.BlockF2FibreFieldBounds",
    "JainFirst.Native.BlockF2FibreFieldTransport",
    "JainFirst.Native.BlockF2TraceBound",
    "JainFirst.Native.BlockF2WeightGauge",
    "JainFirst.Native.StripAnalysis.FibrePartition",
    "JainFirst.Native.StripAnalysis.StripChartLocalInverse",
    "JainFirst.Native.StripAnalysis.StripFibreCutOperator",
    "JainFirst.Native.StripAnalysis.StripFibreCutoffUniform",
    "JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect",
    "JainFirst.Native.StripAnalysis.StripSourceTranslation",
    "JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain",
    "JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripTrace",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceCoefficients",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets",
    "JainFirst.Pairwise.NativeFramedSectionCentreCoefficient",
    "JainFirst.Pairwise.NativeOrdinaryOriginalDirectionalAllStages",
    "JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon",
    "JainFirst.Pairwise.NativeOriginalOrdinaryTranslationOrbit",
    "JainFirst.Pairwise.NativeRetainedContinuationIndexZeroInverse",
    "JainFirst.Pairwise.TrineSpatialGluingTrace",
    "JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransport",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhysicalColumnDefect",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients",
    "JainFirst.Unconditional.ContinuationBreakingTraces.Fixed",
    "JainFirst.Unconditional.ContinuationBreakingTraces.Paper",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase",
    "JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference",
    "JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip",
    "JainFirst.Unconditional.ContinuationPreglueResidual.Compact",
    "JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets",
    "JainFirst.Unconditional.ContinuationPreglueResidual.EndJets",
    "JainFirst.Unconditional.ContinuationPreglueResidual.Norm",
    "JainFirst.Unconditional.SelectedSection.Interfaces",
    "JainFirst.Unconditional.SelectedSection.Planes",
    "JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual",
    "JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Coefficients",
    "JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate"
]
SOURCE_SHA256 = {
    "JainFirst.Analysis.RegionalFiberDifferenceFirstJet": "d88e91b404ed82958e8c72fd915095d4afc4273cff6d5661ff37fbfad89aca49",
    "JainFirst.Analysis.RegionalReadoutJets": "a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d",
    "JainFirst.Analysis.SpatialCoefficientFirstJet": "523ca7ad1e3bc2842ddc2a6e7170288939c31e7643d544df34b87d1ab0a0cc78",
    "JainFirst.Floer.StripDomain": "838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93",
    "JainFirst.Floer.V4.Cards.GeneratorsFlow": "4e82b9bab91fe2a3efbd3990f8c85a7090285ebcc900f17c8105235186b4bb36",
    "JainFirst.Floer.V4.PairExistence.CompactFiberDerivative": "09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b",
    "JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule": "7551d4b64815ee2969835218a968936ee01463b489ec5f2eb5c577aeda375f4b",
    "JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition": "05a84ea72e2f2834d4c8c3c967c26ecbc97cc1c1a25ead461b49c246c6cb553f",
    "JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm": "663b0bf75e744e1436ff42b7b5723ef43aad2221ac8e4c9dcf72cd1b7b8b0206",
    "JainFirst.GraphNativeStripConcentration": "83fcccd9428a947475d8980601d15bd2709f774a4d6f8b2289cf018505145ae1",
    "JainFirst.Native.BlockF2ClosedCore": "cea92d018f3834abf8791ace1eaf150281712d0fff7e59c681c2e9061a429171",
    "JainFirst.Native.BlockF2FibreFieldBounds": "759a94d72323168b93b9ab28f16bea934af905ae68ee8ee4fa34544733f4bc0b",
    "JainFirst.Native.BlockF2FibreFieldTransport": "1c3927e701d025527b8e21616ed8c455a6b06fdae729f19739b0bef98541c02c",
    "JainFirst.Native.BlockF2TraceBound": "b1a3fa15ce3a067247b460d5958815b426bcef0f378c5e0711a2c8657f0616a1",
    "JainFirst.Native.BlockF2WeightGauge": "a79358d0a9bbb45e59c41417e550f826b61971c4242a09131fbb0ab5034e4df4",
    "JainFirst.Native.StripAnalysis.FibrePartition": "2e703c532c38369098266698a82af12d9dc7487dc36594fc4f6ff0f04ff5ff21",
    "JainFirst.Native.StripAnalysis.StripChartLocalInverse": "8e492fd971558bc958c5bad50b808f400fc71366035a41a328cc914fade701f6",
    "JainFirst.Native.StripAnalysis.StripFibreCutoffUniform": "0c1b45c282149808eea8975e198cb467255b1441acc76775a7981fe00ec7789c",
    "JainFirst.Native.StripAnalysis.StripFibreCutOperator": "da397436b3ec44a16af3680936609ab473d386e5b8e7bc739cd1f47a3fbbbbb4",
    "JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect": "c2c9e8d5dbdd341fe7eb22e7aced584057e94b0db80eb6185ad85b7bca147fb2",
    "JainFirst.Native.StripAnalysis.StripSourceTranslation": "5487925a5b7364c0102fa8159e4be7196f11d0a9ede567c30fdaaff9dfe4d470",
    "JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain": "79f6a6593e30e6ba76ef2500e414b6ea4526651224f633c03c33f8fea185b68d",
    "JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification": "82d8f68b6d8e276ae7038e7e1371282c0fa24cdf41ae065294a767eb1bc40212",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators": "199295558e9873d921c219f00032f209d834595259aa51b368347937d7527805",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripTrace": "eff9000871de5778e4975e18088c3d1b48cf59decf580cbe0c2f5aeeed26aa60",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceCoefficients": "3c0308b6d1331eacf770c864c52b0295e224657bf6d5a1499963e90e5698857d",
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery": "b831b36b0e2e2cf5f5f7a1fd91cf19b297efcd06666b08d3065cf1b1fa98e19a",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame": "ecf053ede9ce08fb64d3e85c7fb267b1543a6e5b40f7f2fed5351a05e7a5b848",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound": "075a90bbff26936d83f1c5dd3a01396aa72c98e134e0fafcd35a0acf374ef295",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets": "3eefb1120061f1a60ddd15544ea3a0161dd2ae5e3a303d15f474bd39369082c7",
    "JainFirst.Pairwise.NativeFramedSectionCentreCoefficient": "1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066",
    "JainFirst.Pairwise.NativeOrdinaryOriginalDirectionalAllStages": "62a5c651b85dc4d87912eaed4f1f91c8b3a0127b4a04479a8b2cbeb5683df89b",
    "JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon": "5f553585edd644fd4c07bcbbb371b538068567c2372f6ca93580974ebfdbbcc8",
    "JainFirst.Pairwise.NativeOriginalOrdinaryTranslationOrbit": "6b5fa20261045849dca5a35b0d3aa07d88184f5a0fbe45cd15cefb971df00aaf",
    "JainFirst.Pairwise.NativeRetainedContinuationIndexZeroInverse": "bed49b19c58af395c3eac782803baf6cdb4318ff71e0a3953ac9adf7b7dde6a0",
    "JainFirst.Pairwise.TrineSpatialGluingTrace": "78f27d13f4727f5052172e65e5cb65532c4c95f28e32e870485e67ec4a94057b",
    "JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces": "04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs": "f5b0514f5e4409638964a4e497921f61a95260a4ca8bb8c0a25ede625b48edf2",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransport": "22c709019ead6447c8f8338f3932cffe67804ecdb08c694838d371a2a04097b3",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight": "d1bf0ef2f5b804f86a3e47fbeb85e6038ecb0f70dec8316fed366895dd5bbce8",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment": "fc47b980550979ac4bd111aceb95fff10194965a90b29f30ab52d262e2ac756d",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator": "cf8a6b15dac53d0c2c7ca9e4219e1dc96cd3d5b357da1885e3c8f5f1b2f6ea53",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse": "c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhysicalColumnDefect": "7136b18cd76930d39464146eca303e73bad159db5f44726397d1816fcfe6e16d",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients": "6dba7a643c52032588b8afa23d65c5193c00ea6f66cc2e12d96a377dd73c3a24",
    "JainFirst.Unconditional.ContinuationBreakingTraces.Fixed": "20bb527117dcf8c9d46f4592a289766feb18a9bcc7eb7bef9398b79278646e5b",
    "JainFirst.Unconditional.ContinuationBreakingTraces.Paper": "662342c601d308bf229f28b383a9a3e5158b545389aa7bdadd0e96bb6eb415a4",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase": "9ead7ee3582b2e64838f58196791d6e23f9f3820ab7f16e555e5e060d9f2ed49",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase": "4a1f6ec3191c16a1f3fbb1423aa3f18f0d74de40969dea4bc86dac4a2cd97221",
    "JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference": "269a460507e79d3824b495f7c6957f32de9dea91f5a92dc0b6537cb13cbb826b",
    "JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip": "6641b8d0f6c4916ea4359b2d1bb1f267a4d4e4e9adf4efd69b4954eb2d06cfe9",
    "JainFirst.Unconditional.ContinuationPreglueResidual.Compact": "75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497",
    "JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets": "9ef4dc957964e6c9efb5e7d45ad25d0ff3a711bd2b0457d8bc8009badb868d39",
    "JainFirst.Unconditional.ContinuationPreglueResidual.EndJets": "c8a58ad18132973a2a678137fad0df31b5eec81e3cc32e399bcba6a150dc4bf3",
    "JainFirst.Unconditional.ContinuationPreglueResidual.Norm": "c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9",
    "JainFirst.Unconditional.SelectedSection.Interfaces": "0662053b9b604012a738bccf46281c0a4a0d452581413181647478db377ba860",
    "JainFirst.Unconditional.SelectedSection.Planes": "50584f0fbb3dd454163502051e5f1bd28caf1a5004b6c19cd0e168be65c548e8",
    "JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual": "ff3111fac32aac6ac88e0448d1a2613dc851ad816a147f486a65674e59da9b02",
    "JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Coefficients": "cabdd2bfadbd7b5726e7120be88884fc33ce4e4382ffd9c065f5fa77704f1921",
    "JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate": "a12c24e3cbf61f8c6875ea5d9ac104236c8cc273d8941fb6c5e8ade29b6ae880"
}
EXISTING_OWNED = set(ROOTS)
FRONTIER_REFS = {
    "ordinary": {
        "ref": "df3273321b631ac2ab174bb29d0fc3a43e9a3404",
        "tree": "e71c2425af401cbcd39b9055ad806476d312f960",
        "prefix": "docs/research/continuation-readout-retention-6e96/ordinary-signed-splice-audit-candidate/",
        "status": "frozen source-only ordinary14; audit15 reviewed; not compiled"
    },
    "half18": {
        "ref": "1110dbba04601e2df11d1cff322ba1611ca626d4",
        "tree": "7484d877894bc563afc058596e4eb8e01ffb3cdf",
        "prefix": "",
        "status": "pending HALF18; not accepted by this closure job"
    }
}
FRONTIER_SOURCES = {
    "JainFirst.Analysis.TubeHamiltonianResidualCovariance": {
        "group": "half18",
        "bytes": 11014,
        "sha256": "242ad38d8819bd08b29f512d6d323e5a7f30173b1161f6da01d3034f7b63aae1",
        "git_blob": "f158ed311ef5b257200509bc60c21a5c650fd1e4"
    },
    "JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet": {
        "group": "half18",
        "bytes": 11788,
        "sha256": "b6e60d610426ebe7ffc6f982475ad42aae7d3863c2d92b160b7948f73225b7fd",
        "git_blob": "0dd337136e037bb0bae426d15124466a82bcb4c9"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn": {
        "group": "ordinary",
        "bytes": 20442,
        "sha256": "a1ffac9b669c54381c745b34f47a03beaafec2630e97839e819d5680f8089690",
        "git_blob": "decc7b0396b418ff03c7ab8fbbbadefbff4107bc"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice": {
        "group": "ordinary",
        "bytes": 21101,
        "sha256": "0514c72bc0e246457317f03ccced05a5fbde9f5677443f4358db53eafa1dac9b",
        "git_blob": "bae5a96a70e71af048a4b14b1a6d96c7438d2d59"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet": {
        "group": "half18",
        "bytes": 11364,
        "sha256": "9b1f95fa9c716bbf212db3f6a4f5e4b6f8f47f40d825d838fe7f19e1d39cd8a9",
        "git_blob": "2286b927447d19455465f6492538a602d038e254"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance": {
        "group": "half18",
        "bytes": 11113,
        "sha256": "c494be513ba13c7c3bc130ec3018701a7a27b3b077f3d774f4ce0581ad2699b5",
        "git_blob": "01ef2db7f2b07dae5add8bb8dcceb896902c5957"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient": {
        "group": "ordinary",
        "bytes": 20483,
        "sha256": "7550fc2558656d99a0afdef64164300eb85bce3f44bbef5b5de32a240ad4889f",
        "git_blob": "680ee782c1db6ac01495cf49166278569d8523d9"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators": {
        "group": "ordinary",
        "bytes": 36290,
        "sha256": "ac0744cd1207840e2cd9bfb21d2ffaebcae293b8e02666b21d3668d8cae6f2ea",
        "git_blob": "d585394bf80e41cc683c206354cd1f0e00fb074f"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps": {
        "group": "ordinary",
        "bytes": 30799,
        "sha256": "c488e3d6a5f7d4e49fee761dfdfbee2a7ce28a69f11daa7695f2840171ef6b14",
        "git_blob": "05cd0028dcb0730ca9680a9a6f676c0797285c8c"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol": {
        "group": "half18",
        "bytes": 27141,
        "sha256": "a09470ac09e06a28483209d3e31dc3f16ce59f33d9eae1125ade0f969814a04e",
        "git_blob": "76c5383479f568f8e907558ba9a292e6e3fa9dbb"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout": {
        "group": "half18",
        "bytes": 23421,
        "sha256": "d2c8f0c974f39092add6d57a0a09cb563744d4cc38c18225ba6634f02d014c49",
        "git_blob": "0cf421fc93e1ccffc5b80256beffcfaadaa46a54"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch": {
        "group": "ordinary",
        "bytes": 12771,
        "sha256": "3114fc069257bd944f5bbc471ec911be823fc725396e38113d9db5e2f5b831ee",
        "git_blob": "42c47a8f245b624b94102cfb98a91e71f949e5e3"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound": {
        "group": "half18",
        "bytes": 22647,
        "sha256": "d1f2ec3c0cfaeb775f5d7f8bb6bc6858f5be2b1ce78642c6b2af6be77ab452c9",
        "git_blob": "c7e3bcc612a68e8cfe6dd81755e631bdc20dde0e"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars": {
        "group": "ordinary",
        "bytes": 15460,
        "sha256": "2127b09a3d942b03841c0a9592b2086c6baa1014a7eaebda14bd99d1fd753412",
        "git_blob": "6346e0da6c4ac4be980f236916ca8e3bcb00d100"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame": {
        "group": "ordinary",
        "bytes": 12011,
        "sha256": "efd79983dce89488db353491ae23edd1e3ce1b50b870b31cd501acc04ee5e66c",
        "git_blob": "f30d6fc37b9848b7873c7d8938a66d10580bf1eb"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform": {
        "group": "half18",
        "bytes": 12197,
        "sha256": "c7fe8307bd250d161b04c49a017face758eea276e02e064be6d07bc490fc68ed",
        "git_blob": "db1bda4a9da9e1eb86a759ac9667b56d3b51f532"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame": {
        "group": "ordinary",
        "bytes": 26594,
        "sha256": "ff611bda8c159fae973bfcc956a331af602c674e3f4adceb5cd8ee1b554d319f",
        "git_blob": "a2e3a583b30823405d7b9f9752b1375c0745a012"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal": {
        "group": "ordinary",
        "bytes": 14386,
        "sha256": "8aaf9f318cb39d4a85dd88af5f3c736436134f348a1dc692e73ade0686011369",
        "git_blob": "a1957fcb52bd37be65169bef4e4b37520a084c4a"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance": {
        "group": "half18",
        "bytes": 23638,
        "sha256": "9a7b5d682531927e830f15d436dc80176e3e5ddc107c482a1d9d9e8aea27d287",
        "git_blob": "3d7ec7903b2cfc497c8b56f8433a2f7523d54818"
    },
    "JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps": {
        "group": "ordinary",
        "bytes": 18427,
        "sha256": "e5ae0efdbbfcfdead2c25ff8d8686436a41bb860196288536c7888f091095836",
        "git_blob": "076aefce86c27873cc8946bccb71c12e9c344362"
    },
    "JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice": {
        "group": "ordinary",
        "bytes": 21102,
        "sha256": "6329a24df6b28b73b9f1d7dc43bb169512e7eda92313ad092568b3582f23612b",
        "git_blob": "342e08fff45f7b9952855861915c38d24ec722f7"
    },
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly": {
        "group": "ordinary",
        "bytes": 19587,
        "sha256": "826364e5f43efac7b390002a66fcf5af7f909cac98c91a2dd58854c2247c1b32",
        "git_blob": "c6c04943fc265100bd532be000298d144a63eb83"
    },
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn": {
        "group": "ordinary",
        "bytes": 20765,
        "sha256": "d765928d6ef83f986da80867905bfbed1318cfa41596e8d9efeafc8d5e2f37ae",
        "git_blob": "42ee3dc62b100965de135c00dbf2af14fc900547"
    },
    "JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal": {
        "group": "half18",
        "bytes": 8232,
        "sha256": "4055a50f89889f691dbbe7f19d5d23ce6f6230fb64488182b7c54197fcabeafa",
        "git_blob": "5df8930a97e4c5a4d92a0907dad695df73b812cf"
    }
}
FRONTIER_EXTERNAL = [
    "Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff",
    "Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv",
    "TauCeti.Geometry.Manifold.SmoothEmbedding.Basic"
]
FRONTIER_WORKFLOW_SHA256 = {
    "ordinary": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599",
    "half18": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45"
}
PROOF_TREE = "00bf4ca30b44ad58645a214e2adda87d2eb9b82d"
MAIN_TREE = "63c391ec0619b9ba780cc59a0e2d5979d500b845"
CONTROLS = [
    "tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
]
CONTROL_PINS = {
    "tools/lean/ci.py": {
        "proof": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
        "main": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
    },
    "tools/lean/local_ci.py": {
        "proof": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
        "main": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"
    },
    "tools/lean/lean_gate.py": {
        "proof": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
        "main": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"
    },
    "lake-manifest.json": {
        "proof": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
        "main": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10"
    },
    "lean-toolchain": {
        "proof": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "main": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
    },
    "lakefile.toml": {
        "proof": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "main": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d"
    },
    ".github/workflows/lean-ci.yml": {
        "proof": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599",
        "main": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599"
    }
}
KNOWN_CHANGED_INHERITED = {
    "JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean": {
        "proof": "54e2109ce9aceb7494219047463b81a0c3f0c6c0",
        "main": "5e260612522b652c2383ad5a0e034b57f4d3771d"
    },
    "JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean": {
        "proof": "e38317e53f797d12a52703c36b9f9da8dd2e1af3",
        "main": "6277c8c484c2daef37df704d92ce4118f86fb28a"
    }
}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*")

def git(*args):
    return subprocess.check_output(["git", *args])

def require(test, message):
    if not test:
        raise ValueError(message)

def inventory(ref):
    rows = git("ls-tree", "-r", "-z", ref, "--", "JainFirst", "JainFirst.lean").split(b"\0")
    result = {}
    for row in rows:
        if not row:
            continue
        left, raw_path = row.split(b"\t", 1)
        mode, kind, oid = left.decode("ascii").split()
        path = raw_path.decode("utf-8")
        require(kind == "blob" and mode == "100644", "Nonregular project entry: " + path)
        require(path not in result, "Duplicate project path")
        result[path] = oid
    return result

def imports(source):
    # Read only Lean's initial module/import header. Nested block and line
    # comments are skipped structurally, so documentation cannot add imports.
    pos, size, words = 0, len(source), []
    while pos < size:
        if source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = size if end < 0 else end + 1
        elif source.startswith("/-", pos):
            depth, pos = 1, pos + 2
            while depth:
                require(pos < size, "Unclosed header comment")
                if source.startswith("/-", pos):
                    depth, pos = depth + 1, pos + 2
                elif source.startswith("-/", pos):
                    depth, pos = depth - 1, pos + 2
                else:
                    pos += 1
        else:
            match = re.match(r"[A-Za-z_][A-Za-z0-9_.]*", source[pos:])
            if match is None:
                break
            word = match.group()
            if word in ("module", "prelude"):
                pos += len(word)
                continue
            start = pos
            prefix = re.match(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?", source[pos:])
            if prefix is None:
                break
            pos += len(prefix.group())
            match = MODULE.match(source, pos)
            require(match is not None, "Unsupported import syntax at " + str(start))
            words.append(match.group())
            pos = match.end()
            # The repository uses one imported module per declaration. Reject
            # extra tokens on the same line instead of silently losing them.
            tail = source[pos:source.find("\n", pos) if "\n" in source[pos:] else size].strip()
            require(not tail or tail.startswith("--") or tail.startswith("/-"),
                    "Unsupported multi-module import")
    return words

require(git("rev-parse", "HEAD").decode().strip() == MAIN, "Wrong pinned main checkout")
require(git("status", "--porcelain") == b"", "Dirty checkout")
require(git("rev-parse", PROOF + "^{tree}").decode().strip() == PROOF_TREE, "Wrong accepted proof tree")
require(git("rev-parse", MAIN + "^{tree}").decode().strip() == MAIN_TREE, "Wrong pinned main tree")
require(len(ROOTS) == 60 and len(set(ROOTS)) == 60 and set(ROOTS) == set(SOURCE_SHA256), "Wrong sixty-seed inventory")
require(EXISTING_OWNED == set(ROOTS), "Wrong existing boundary-seed inventory")
old, current = inventory(PROOF), inventory(MAIN)
owned = {m.replace(".", "/") + ".lean" for m in ROOTS}
existing_owned_paths = {m.replace(".", "/") + ".lean" for m in EXISTING_OWNED}
for path in owned:
    require(path in old, "Owned source is missing: " + path)
    if path in existing_owned_paths:
        require(current.get(path) == old[path], "Existing owned source differs: " + path)
    else:
        require(path not in current, "New owned source collides with pinned main: " + path)
for path, pins in KNOWN_CHANGED_INHERITED.items():
    require(path not in owned, "Changed inherited path was reclassified as owned")
    require(old.get(path) == pins["proof"] and current.get(path) == pins["main"],
            "Changed inherited source identity mismatch: " + path)
control_records = []
require(set(CONTROL_PINS) == set(CONTROLS) | {".github/workflows/lean-ci.yml"}, "Wrong seven-control inventory")
for path, pins in CONTROL_PINS.items():
    before = git("show", PROOF + ":" + path)
    after = git("show", MAIN + ":" + path)
    require(hashlib.sha256(before).hexdigest() == pins["proof"], "Original control pin mismatch: " + path)
    require(hashlib.sha256(after).hexdigest() == pins["main"], "Current control pin mismatch: " + path)
    for ref, raw in [(PROOF, before), (MAIN, after)]:
        oid = git("rev-parse", ref + ":" + path).decode().strip()
        require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid,
                "Control Git object mismatch: " + path)
    if path in CONTROLS:
        require(before == after, "Compiler configuration or shared driver changed: " + path)
    else:
        require(before == after, "Shared default workflow differs from the reviewed common pin")
    control_records.append({"path": path, "proof_sha256": pins["proof"], "main_sha256": pins["main"],
                            "identical": before == after})
# Bind the frozen research frontier to the exact sixty existing main seeds.
# This establishes source reachability only; neither frontier group is accepted here.
require(set(FRONTIER_REFS) == {"ordinary", "half18"}, "Wrong frontier reference inventory")
require(len(FRONTIER_SOURCES) == 24, "Wrong frontier source inventory")
require(sum(row["group"] == "ordinary" for row in FRONTIER_SOURCES.values()) == 14,
        "Wrong ordinary implementation count")
require(sum(row["group"] == "half18" for row in FRONTIER_SOURCES.values()) == 10,
        "Wrong pending HALF implementation count")
require(not (set(FRONTIER_SOURCES) & set(ROOTS)), "Frontier owner reclassified as boundary seed")
for row in FRONTIER_REFS.values():
    require(git("rev-parse", row["ref"] + "^{tree}").decode().strip() == row["tree"],
            "Wrong frozen frontier tree")
frontier_control_records = []
for name, group in FRONTIER_REFS.items():
    for path, pins in CONTROL_PINS.items():
        raw = git("show", group["ref"] + ":" + path)
        expected = FRONTIER_WORKFLOW_SHA256[name] if path == ".github/workflows/lean-ci.yml" else pins["proof"]
        require(hashlib.sha256(raw).hexdigest() == expected, "Frozen frontier control pin mismatch: " + name + ":" + path)
        oid = git("rev-parse", group["ref"] + ":" + path).decode().strip()
        require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid,
                "Frozen frontier control Git object mismatch: " + name + ":" + path)
        if path in CONTROLS:
            require(raw == git("show", PROOF + ":" + path), "Frozen frontier compiler/package control changed: " + name + ":" + path)
        frontier_control_records.append({"group": name, "path": path, "sha256": expected})
frontier_records = {}
for module, pin in FRONTIER_SOURCES.items():
    require(MODULE.fullmatch(module) is not None and module.startswith("JainFirst."),
            "Noncanonical frontier module")
    require(pin["group"] in FRONTIER_REFS, "Unknown frontier source group")
    group = FRONTIER_REFS[pin["group"]]
    path = group["prefix"] + module.replace(".", "/") + ".lean"
    rows = [row for row in git("ls-tree", "-z", group["ref"], "--", path).split(b"\0") if row]
    require(len(rows) == 1, "Missing or ambiguous frozen frontier source: " + path)
    left, raw_path = rows[0].split(b"\t", 1)
    require(left.decode("ascii").split() == ["100644", "blob", pin["git_blob"]]
            and raw_path.decode("utf-8") == path, "Frozen frontier tree entry mismatch: " + path)
    raw = git("show", group["ref"] + ":" + path)
    require(len(raw) == pin["bytes"] and hashlib.sha256(raw).hexdigest() == pin["sha256"],
            "Frozen frontier byte pin mismatch: " + path)
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == pin["git_blob"],
            "Frozen frontier Git object mismatch: " + path)
    frontier_records[module] = {"module": module, "group": pin["group"],
                                "ref": group["ref"], "path": path, "blob": pin["git_blob"],
                                "source_sha256": pin["sha256"], "imports": imports(raw.decode("utf-8"))}
frontier_seen, boundary_seen, frontier_external = set(), set(), set()
frontier_pending = sorted(module for module, pin in FRONTIER_SOURCES.items() if pin["group"] == "ordinary")
while frontier_pending:
    module = frontier_pending.pop()
    if module in frontier_seen:
        continue
    frontier_seen.add(module)
    for child in frontier_records[module]["imports"]:
        if child in FRONTIER_SOURCES:
            frontier_pending.append(child)
        elif child == "JainFirst" or child.startswith("JainFirst."):
            require(child in ROOTS, "Unbound frozen-frontier boundary: " + child)
            boundary_seen.add(child)
        else:
            frontier_external.add(child)
require(frontier_seen == set(FRONTIER_SOURCES), "An expected frontier owner is unreachable")
require(boundary_seen == set(ROOTS), "Frozen frontier does not reach exactly all sixty seeds")
require(frontier_external == set(FRONTIER_EXTERNAL), "Unexpected frozen-frontier external import")
frontier_bytes = (json.dumps([frontier_records[module] for module in sorted(frontier_records)],
                            sort_keys=True, separators=(",", ":")) + "\n").encode()
seed_bytes = (json.dumps({module: SOURCE_SHA256[module] for module in sorted(ROOTS)},
                        sort_keys=True, separators=(",", ":")) + "\n").encode()
seen, external, records, pending = set(), set(), [], list(ROOTS)
while pending:
    module = pending.pop()
    if module in seen:
        continue
    seen.add(module)
    require(MODULE.fullmatch(module) is not None, "Noncanonical module")
    path = module.replace(".", "/") + ".lean"
    require(path in old, "Missing original project import: " + path)
    if path not in owned:
        require(current.get(path) == old[path], "Changed or missing reachable import: " + path)
    raw = git("show", PROOF + ":" + path)
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == old[path],
            "Original project Git object mismatch: " + path)
    if path in owned:
        require(hashlib.sha256(raw).hexdigest() == SOURCE_SHA256[module], "Accepted owned source pin mismatch: " + path)
    source = raw.decode("utf-8")
    children = imports(source)
    records.append({"module": module, "blob": old[path],
                    "source_sha256": hashlib.sha256(raw).hexdigest(),
                    "imports": children})
    for child in children:
        if child == "JainFirst" or child.startswith("JainFirst."):
            pending.append(child)
        else:
            external.add(child)
reachable_paths = {module.replace(".", "/") + ".lean" for module in seen}
require(not (set(KNOWN_CHANGED_INHERITED) & reachable_paths),
        "A changed inherited source is reachable from the accepted roots")
require(owned <= reachable_paths, "An accepted root was omitted from traversal")
records.sort(key=lambda row: row["module"])
closure_bytes = (json.dumps(records, sort_keys=True, separators=(",", ":")) + "\n").encode()
require(git("status", "--porcelain") == b"", "Checkout changed")
print(json.dumps({
    "status": "PASS-exact-ordinary15-boundary-import-closure",
    "original": PROOF, "main": MAIN,
    "boundary_seed_count": len(ROOTS),
    "boundary_seed_pin_record_bytes": len(seed_bytes),
    "boundary_seed_pin_record_sha256": hashlib.sha256(seed_bytes).hexdigest(),
    "project_module_count": len(records), "unchanged_ancestor_count": len(records) - len(ROOTS),
    "closure_record_bytes": len(closure_bytes),
    "closure_record_sha256": hashlib.sha256(closure_bytes).hexdigest(),
    "external_import_count": len(external),
    "frontier_ordinary_ref": FRONTIER_REFS["ordinary"]["ref"],
    "frontier_pending_half18_ref": FRONTIER_REFS["half18"]["ref"],
    "frontier_ordinary_count": 14, "frontier_pending_half18_count": 10,
    "frontier_reached_owner_count": len(frontier_seen),
    "frontier_reached_seed_count": len(boundary_seen),
    "frontier_external_imports": sorted(frontier_external),
    "frontier_record_bytes": len(frontier_bytes),
    "frontier_record_sha256": hashlib.sha256(frontier_bytes).hexdigest(),
    "frontier_all_six_common_controls_equal": True,
    "frontier_default_workflow_sha256": FRONTIER_WORKFLOW_SHA256,
    "controls_equal": sorted(CONTROL_PINS),
    "controls": control_records,
    "existing_seed_count": len(EXISTING_OWNED),
    "changed_inherited_paths_outside_closure": sorted(KNOWN_CHANGED_INHERITED),
    "original_tree": PROOF_TREE, "main_tree": MAIN_TREE,
    "shared_workflow_qualification": "All seven original/current controls are byte-identical. Both frozen frontier refs have the same six compiler/package/driver controls; their default-workflow hashes are explicitly split. No default workflow is executed here.",
    "qualification": "Actual source closure of all sixty exact boundary seeds after checking the frozen fourteen ordinary and ten pending HALF18 owners. Source-only compatibility at these exact commits; no Lean execution, HALF acceptance, Ordinary15 promotion, or mathematical acceptance. The complete graph stays internal and is represented only by its derived size/hash. External packages are pinned by identical lake-manifest, toolchain and lakefile."
}, indent=2, sort_keys=True))
