# Independent source review of two hosted-build repairs

Reviewer: integration_reviewer, independent of the repair author integration_recovery.
Repository: gexahedron/unit-vector-flows-lean.
Baseline: dd25f369ef16bfe6896d05ca6a339fdfaa7fab19.
Scope: only FiniteHStateIndex.lean and NonnegativeEndPackage.lean in
JainFirst/Unconditional/ContinuationActualIndexAttachment/.

## Decision and limits

PASS for the exact source changes identified below. The two candidates are narrowly scoped elaboration repairs and preserve the mathematical theorem statements. They may be published as source checkpoints. This is not compiler acceptance, not a completed final Audit, and not permission to mark cylindrical-comparison--actual-index-attachment complete. A fresh build of the complete current source and the agreed exhaustive Audit/type/contract evidence remain required.

No Lean process or executor was run during this review: the runtime was unavailable. The reviewer used independently fetched immutable GitHub blobs, exact text comparisons, and independently recomputed UTF-8 SHA-256 digests. The old hosted run is diagnostic evidence only.

## Exact source binding

| Source | Baseline Git blob | Reviewed replacement Git blob | Replacement SHA-256 | UTF-8 bytes |
| --- | --- | --- | --- | --- |
| FiniteHStateIndex.lean | f082136de55df4875577b778d70a95935c6c0974 | 9ab4c38208c9e6568483b5d7e1018d02ee711543 | 189eaa3ac17f62f0331f9836d3724a93176b785e964b2ffd81d9982d038762b2 | 16658 |
| NonnegativeEndPackage.lean | 59539f3029b98f59b62c3aa2dba01100de17c684 | d5c544671649864f55749fdb53c08aa07e7362d3 | 0dceb62bb089b2abf5108b1c8ac2734bae6852d84bf25e7a630205ddcbcf53a7 | 12778 |

Baseline SHA-256 digests were also recomputed:
FiniteHStateIndex = f1a3590b42a6dc6843211ebbae61da2ee254b9c69ed1f6d5b55951450718224c;
NonnegativeEndPackage = f7ba291cd1becb2b684abcccb7021bf8172b134fea05e67592b109bdde879944.

## FiniteHStateIndex

An independent reconstruction from the baseline using exactly four unique text substitutions equals the entire replacement blob:

1. Add NativeInterface to the existing open command.
2. Open _root_.JainFirst.Unconditional.ContinuationData.
3. Add three local instances derived from existing finite-dimensional data: FiniteDimensional over the real continuous linear maps Fibre to Ambient; FiniteDimensional over the maps Point to Feature; ProperSpace FeatureJet.
4. Copy hRot into a hypothesis hRotFields of the same MovingFrameRotationData v F type, then destructure hRotFields instead of consuming hRot.

The complete theorem statement of finiteH_stateIndex_of_originalGeometry, from the theorem keyword through its conclusion before the proof, is byte-for-byte unchanged. In particular, the existing 0 ≤ T hypothesis, both admissible continuation families and fixed parameters, original map and spatial tube S, physical readout, boundary planes, full end-jet data, weight and spectral realization, literal nonlinear section, derivative identities, normalized analytic packet, and actual residual identity remain unchanged. There is no new mathematical hypothesis.

The namespace additions were checked against the definitions themselves:
AdmissibleContinuationFamily is in JainFirst.Unconditional.ContinuationData (PerturbationCore.lean, blob 183703acf65bc3d2c147076162b8f1c03fb6aa57);
Chord is in JainFirst.NativeInterface (Data.lean, blob 3f7a07a61218eaf8e46482d51d412ddd194dfa45);
AdmissibleWeight is in JainFirst.NativeInterface (Sobolev.lean, blob e5d7bd1329d92e2ebe94d4eca772c7cd3a361832).
The additions make the intended imported identifiers available without changing autoImplicit.

The three local instance declarations exactly match those already present for the same concrete Fibre, Ambient, Feature and FeatureJet types in the independently reviewed interop consumer, blob bd4a285eb6361f2b35e4994f44ba13e7d7d91e71. They use ContinuousLinearMap.finiteDimensional and FiniteDimensional.proper, deriving facts from the existing finite products and Fintype D. They add neither a parameter nor an axiom. This is supported by the actual SpatialStripTube.spatialSection source (blob 2469889f99536273699b24547959c5ad0d5fbb5b), whose surrounding variables include ProperSpace E and ProperSpace Z, and whose definition retains these requirements. The generic Cartesian linearization and sameIndexData modules independently declare the corresponding local finite-dimensional and proper-space instances (blobs 179fc6ae53506da62bff9c6139ae5368f795e586 and 62e37a7da657dfe74018ad5f801f7f80eac812cb). The old diagnostic did not successfully print the failed class expressions, so this is a source-supported requirement repair, not a claim that those diagnostic class failures have been reproduced or completely discharged.

The hRot change preserves the original witness for later uses while destructuring a copy of precisely that witness. No geometric datum is replaced and no existence claim is introduced. Apart from this two-line binder-hygiene change, the proof body is byte-for-byte unchanged. Imports, heartbeat settings, transparency options, autoImplicit false, and the strict expected axiom guard are unchanged.

## NonnegativeEndPackage

The entire replacement is obtained by one unique substitution:
open JainFirst.Unconditional.ContinuationActualIndex
becomes
open _root_.JainFirst.Pairwise.

The former namespace is unavailable under this file's actual imported context. The moved end-package proof uses Pairwise definitions and subnamespaces. Its maintained prototype, FiniteTranslatedSelectedHEndPackage.lean, is itself declared in JainFirst.Pairwise.NativeCylindricalSelectedComparison (blob 533e92f8dbe10bd5eb46f629e21d801a8453a328). Restoring the parent Pairwise open supplies the original resolution context for GraphTrace and the other Pairwise names. The existing explicit open of NativeCylindricalSelectedComparison remains.

Every theorem statement, proof body, import, option and axiom guard in the replacement is byte-for-byte unchanged from the baseline. The already implemented nonnegative-neck route is retained. This patch does not weaken an end assumption or change an endpoint family, weight, ordered chord, class, or index convention.

## Diagnostic relevance and the already repaired K binder

Hosted run 48385109274 / job 148593340378 checked synthetic merge ed4c5c673d259f851bf76cf8532efc041d97fdc3, with PR source 3f330a94e03ab4a97320d49e676421818987b12e. It did not build the baseline or these replacements.

The immutable diagnostic blocks are 3e262d88327eb87a983e7400fb1dafbc4c87a6e3 (StateIndex) and ff3aadcab7933e33f687750d98f6e2de289d4b53 (EndPackage). The missing namespace and consumed-hRot sites still occur in baseline StateIndex even though its nonnegative route had changed since the run. EndPackage is byte-identical between that old source and the baseline. These facts make the source-level diagnoses relevant; they do not transfer the old run into a current build result.

The old RetainedKRelativeIndex binder failure must not be treated as an unfixed baseline error. The reviewer separately checked the exact old blob 971f11c89ae7500b53b8d0b53ff041511b8e4471 and baseline blob 95feccee55998637662777d58e7eedbc6f8c076f: the baseline already expands the two alias-bearing Q/hQ variable types to their literal productStructure/manuscriptUpper expressions, and that exact substitution accounts for the entire file difference. No additional K edit is included in this repair review.

## Relationship to the integration review

The separate review of the 44-root / 77-head integration is blob 375bbd55e9dd1e4a652c06f0e0dc968f550e63db, with binding blob 7eb9f4d785a48ddc9a0b03264cb7af4df5d702b4. Its statement that the integration overlay preserves all 43 old implementation files concerns that overlay alone. The present patch intentionally changes exactly the two old source files listed above; it does not silently inherit the stronger unchanged-files statement.

The recovered consumer, Audit, manifest and three exact peer files are outside these two repairs. Their previously reviewed bindings remain separate. The action and prerequisite contracts are not altered, no paper change is proposed by these elaboration fixes, and the guarded axiom set is not relaxed. The old run's sorryAx output is a consequence reported by its failed elaboration and remains a failure, not an acceptable axiom certificate.

## Required next evidence

Publish these source checkpoints with their exact bindings, then obtain a fresh common build/gate for the complete current tree and a complete successful Audit/type/contract transcript. Independent evidence review must attach to that exact built tree before any final acceptance or action promotion. This review certifies only the scoped source preservation and rationale above.
