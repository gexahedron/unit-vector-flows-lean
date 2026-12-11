# Second hosted evidence review: physical continuation jets

## Result

The second artifact passes the frozen v2 reviewer's integrity and source-binding checks. **The incremental build nevertheless failed, so no fresh strict receipt or audit was produced. All twelve implementation roots and `ApplicationAudit` remain pending strict acceptance.** The helper returned `incomplete-hosted-evidence`, exit code `2`; no mathematical or blueprint acceptance follows.

Four additional implementation modules now have explicit successful incremental build lines: `CentralMoving`, `CoherentFamilies`, `EndpointEquation`, and `EndpointJets`. Three other implementation modules retain byte-identical output facets from the first attempt. The remaining reported failures are `CentralPaperGeometry`, `EndpointPaperGeometry`, and `RetainedFamilies`. This is measurable compiler progress, with the fresh acceptance gate still outstanding.

## Exact provenance

| Item | Commitment |
| --- | --- |
| Run / attempt | `48349680760` / `1` |
| Job | `148466444110` |
| Controller | `6fc5ecb5227f2817c61dffc20d75f2b32527dbdd` |
| Proof source | `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5` |
| Proof tree | `9ef513b9b119d05c339f8c7ebc9b4872f7f09d71` |
| Artifact ID | `16306929004` |
| ZIP | `hosted-second.zip`, 4,401,584 bytes |
| ZIP SHA-256 | `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673` |
| Internal run directory | `runs/1796834142367108834` |
| Incremental exit code / duration | `1` / `285.303` seconds |
| Incremental log SHA-256 | `eae8d01647253b59119a5d9985075eab9121f8e50fd9d2ef6377a4847ec6a846` |
| Frozen v2 reviewer SHA-256 | `2f114e29934ec99e3ac095ae1bc77cfe6e24ccd5ffe3d84856a77747f4b62562` |

Independently retrieved GitHub run, job, and artifact API snapshots match every frozen identity, the artifact digest, and its size. At observation time the overall job was still packaging its reusable checkpoint after the failed build stage. The snapshots are consequently not evidence of a final overall job conclusion. The completed compiler summary and log establish the incremental failure.

The ZIP contains **143 inventoried entries plus the inventory itself**, totaling 144 files and 54,240,576 uncompressed bytes. All file hashes and safe unique archive paths passed review. The reviewer binds **3,314 project source files** to immutable Git blobs at the corrected proof commit and verifies the recorded before/after source inventory is stable. It also checks the explicit 12+1 ownership, unchanged generic core, package/compiler identity, configuration, common checker/gate, and bound source copies.

## Exact module status

All short names below have prefix `JainFirst.Unconditional.ContinuationJets.`. Inherited files are labeled separately from new build results.

| Owned root | Recorded progress | Preserved files | Fresh strict status |
| --- | --- | --- | --- |
| `ApplicationAudit` | No completed incremental build reported | None | Pending |
| `CentralFixed` | Reused first-attempt progress; source and six payloads unchanged | Six Lean facets + C/Lake metadata (15 files) | Pending |
| `CentralMoving` | Built in second attempt | Six Lean facets + C/Lake/setup metadata (16 files) | Pending |
| `CentralPaperGeometry` | Failed in second attempt | Setup metadata only (1 file) | Pending |
| `CentralRecovery` | Reused first-attempt progress; source and six payloads unchanged | Six Lean facets + C/Lake metadata (15 files) | Pending |
| `CoherentFamilies` | Built in second attempt | Six Lean facets + C/Lake/setup metadata (16 files) | Pending |
| `CompactApplication` | No completed incremental build reported | None | Pending |
| `EndpointEquation` | Built in second attempt | Six Lean facets + C/Lake/setup metadata (16 files) | Pending |
| `EndpointJets` | Built in second attempt | Six Lean facets + C/Lake/setup metadata (16 files) | Pending |
| `EndpointPaperGeometry` | Failed in second attempt | Setup metadata only (1 file) | Pending |
| `Paper` | No completed incremental build reported | None | Pending |
| `PaperClosedLabels` | Reused first-attempt progress; source and six payloads unchanged | Six Lean facets + C/Lake metadata (15 files) | Pending |
| `RetainedFamilies` | Failed in second attempt | Setup metadata only (1 file) | Pending |

For `CentralRecovery`, `CentralFixed`, and `PaperClosedLabels`, the first and second proof commits contain identical source bytes. All **eighteen** corresponding Lean payload facets are also byte-identical between the two bound artifacts. Those modules have no new successful build line in the second log; their presence is explained by restored progress. This cross-attempt continuity is recorded separately in `hosted-second-partial-output-continuity-v2.json`.

Seven implementation modules therefore have full Lean payloads in the second artifact: six facets per module, forty-two payload files in total. The three currently failed roots have only `.setup.json` remnants. `Paper`, `CompactApplication`, and `ApplicationAudit` have no preserved output. Every partial file hash is retained in the machine-readable review; original bytes remain in the ZIP. File presence is never counted as a fresh check.

## Classified source diagnostics

The second incremental log contains **43 error headers**, with no dropped messages or truncated diagnostic contexts in the JSON report.

| Root | Error count | Supported classification |
| --- | ---: | --- |
| `CentralPaperGeometry` | 3 | At `51:23`, quotation prechecking rejects a projection in local notation for the nondegeneracy proof; `96:48` then reports its notation elaborator missing. At `128:7`, `movingLowerTrack` is ambiguous between the continuation and selected-comparison namespaces. |
| `EndpointPaperGeometry` | 11 | At `139:22`, quotation prechecking rejects the projection in local notation for the upper support. Five later errors report its missing notation elaborator, and five report ambiguous `movingLowerTrack`. Exact locations and compiler contexts are preserved. |
| `RetainedFamilies` | 29 | Four `ProperSpace` synthesis errors occur at `55:4`, `57:4`, `71:29`, and `73:25`; `70:53` reports unknown `sphereProductInclusion_isometry`. Twenty-four repeated unknown-constant diagnostics for the hygienic `D` notation occur at lines 89–92. |

These are source elaboration, namespace/notation, and instance-availability errors. They are distinct from the earlier local externally terminated attempts. Some later diagnostics appear to cascade from earlier notation failures; identifying the exact repair remains the proof authors' task, and a successful rerun must confirm it. This report does not infer a mathematical counterexample from elaboration errors or certify uncompiled repairs.

## Cache continuity and remaining acceptance gate

The artifact records restoration of the scoped cache produced by the first attempt:

`lean-v1-46bc52e7df9951794fac271d46a5013a-a822-f7a5042f886387b56f6c3574d0072e1dee2bdaba-48345728028-1`

Its acceptance text states the required policy that all owned roots receive fresh checks; it is **not a statement that those checks completed in this failed attempt**. The first-attempt payload comparison above supports limited, explicit progress continuity. No multi-gigabyte cache/checkpoint was downloaded for this review.

There are no fresh-root receipts, complete actual-import inventories for fresh roots, or emitted audit records to review in this artifact. The generic helper retains those requirements, but none were exercised here. External dependency payloads absent from the ZIP were not independently rehashed. The next accepted evidence must bind a corrected immutable source commit, complete stable fresh checks for every owned root, and the actual public/contract/dependency/origin/recursive-axiom audit output, followed by separate original-contract review.

## Review files

| File | SHA-256 |
| --- | --- |
| `hosted-second-evidence-review-v2.json` | `1af64dc117b51932847ab7e341a7d8f82a970bd45dc9735543bd3fd15cd902ce` |
| `hosted-second-partial-output-continuity-v2.json` | `a4d88546674c18077206ee684ba4d258113c710437902ff861f34b39e23851de` |
| `hosted-run-api-observation-v2.json` | `94db24979f1b3e824440409cd1d815a05498b0e8f14012328f16d75475fe3e3b` |
| `hosted-job-api-observation-v2.json` | `dc2c51706e384bdebeba52b6db4c75a669028c6350bddae87d5d38562bb87a14` |
| `hosted-second-artifact-api-v2.json` | `e4c15bce12f62f0c6f47d328056502eed86acaa031febc77f0abc0a9bb0682c9` |

The frozen v2 helper and its expectation-change addendum remain unchanged. No local Lean execution, repository mutation, GitHub write, duplicate log extraction, or checkpoint download occurred during this evidence review.
