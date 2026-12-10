# Independent source review of the standalone residual-reader evidence verifiers

**Result: PASS for the bounded verifier design. No hosted artifact, Lean receipt, actual audit output, or compiler acceptance is claimed by this report.**

The reviewed scripts are the immutable candidates at [08a5e91b2f91c923fc808e17e73b4373d7c4f211](https://github.com/gexahedron/unit-vector-flows-lean/commit/08a5e91b2f91c923fc808e17e73b4373d7c4f211), under `docs/research/continuation-readout-retention-6e96/residual-readable-review-candidate/`.

| Reviewed item | Exact SHA256 | Bytes |
| --- | --- | ---: |
| `verify-residual-reader-audit-records-2a7ff96.py` | `d23ed60d7f0ca02d5b6d852864486f33f78fc869b0e415938dff23b0dc179d25` | 16,773 |
| `verify-hosted-residual-reader-readable-2a7ff96.py` | `b6585c0a33c6300216f1a754d928a09c2d865d9aa2898bfc7d665d4219b425dd` | 14,853 |
| Original audit-record parser baseline | `66737ede0560f75bf3aa87b2f230e43a2616322293bce1d634dadf1099094da2` | 16,904 |
| Reviewed hosted-readable wrapper baseline | `05235aaf51f32abc0d54ecc2ce871942c80c4c601728d375d8c0f512b09af926` | 16,001 |

## Audit-record specialization

I read the complete residual parser and its exact pinned audit source. A mechanical comparison shows that everything from `def verify(` through the end of the residual parser is byte-identical to the reviewed ten-owner baseline. The specialization changes the descriptive text, the pinned audit hash, the record prefix, and the explicit source-inventory conditions. It does not weaken the actual-record verification.

The pinned audit is `JainFirst/Pairwise/NativeContinuationPreglueResidualReaderAudit.lean` at proof commit `2a7ff96c61da7a23836c93b6dba507154f5fedbf`, Git blob `9be29c8068a8f7d762bc1e1e0735965000816263`, SHA256 `76ca01da57db2f814cf4115df6df80b5995d517cabcb8e9c368b038ddf05c038` (23,702 bytes). The two owned origins are exactly:

- `JainFirst.Analysis.SpatialChartHamiltonianResidualCorrection`.
- `JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound`.

The parser obtains seven theorem contracts and two definition contracts from that pinned source. The two definition-body contracts are exactly `preglueOutputReader` and `preglueReaderResidualCoefficient` in `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft`. It requires both direct public imports and both direct import-all imports. There are no explicit private theorem, private definition, or structure contracts in this contribution. Those empty arrays do not remove generated constants, local instance constants, or private declarations from the exhaustive actual-origin records.

The unchanged verification reconciles every required public type and both bodies with the actual-origin declaration records and their type/body fingerprints. It rejects duplicate or missing contracts, wrong origins or kinds, unsafe/partial declarations, open types, missing stored bodies, and incomplete rendered expressions. Recursive axioms are restricted to `propext`, `Classical.choice`, and `Quot.sound`. Per-origin and total counters are recomputed from the actual declaration records. No private/generated declaration count is predicted from the source inventory.

Recursor-rule right-hand sides remain checked inside the Lean audit. The readable parser checks and sums the emitted nonnegative recursor-rule counters, including the absence of rules when an origin contains no recursor; this record format does not independently print or recheck each rule expression. The parser states this limitation explicitly.

A bounded read-only Python check parsed the script, evaluated its inventory against the exact pinned audit, and obtained the two owners, nine public heads, and two bodies above. Supplying an empty log was rejected with `Public/private printed contracts differ from source inventory`. This check did not execute Lean, Lake, the audit, or any build command.

## Hosted-readable wrapper

I also read the complete hosted wrapper. A second reviewer independently compared it with the pinned baseline and recovered identical verification logic after the explicit source/scope/pin/path/schema substitutions. That exact secondary report is preserved as [residual-readable-wrapper-independent-review.json](residual-readable-wrapper-independent-review.json), SHA256 `086cf1ddf826ea60a81bb720ea0150920b5b19b15a2f9e3af848ef56e2b4a715`.

The wrapper keeps proof source and workflow producer separate:

| Identity | Pinned value |
| --- | --- |
| Proof source | `2a7ff96c61da7a23836c93b6dba507154f5fedbf` |
| Source parent/comparison base | `823065e09d10b0251c770b0f399ce9424fd15f50` |
| Workflow producer | `3571ea2d62fa0b1fb2a0f9850890101c785cc851` |
| Run and attempt | `48524213011`, attempt `1` |
| Workflow path | `.github/workflows/residual-reader-reviewed-cache-6e96.yml` |
| Workflow SHA256 | `f3a3364103111793a0fa116e537fc399a6feb4a285a7fd91a2d80f93ee93ba2c` |
| Contribution manifest SHA256 | `5fccbfe3c986ed71fe9193a605f49d2aadb1d137bb953d599ea15a73213e5f91` |
| Official Lean compiler SHA256 | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |

The manifest selects exactly the two implementation roots and the audit. The secondary review checked all three immutable source hashes, all seven unchanged source/configuration/controller pins, the manifest, the workflow, and the exact parent comparison.

The wrapper preserves the original ZIP size/digest and exact member inventory checks, canonical relative paths, duplicate/symlink rejection, and equality between each materialized text member and its original ZIP bytes. It binds the original API metadata and copied producer fields to the expected repository, workflow, branch, source, run, and attempt.

All three fresh records are mandatory. Each must report success, exit zero, stable inputs, the pinned source/compiler/configuration, and the original warning-as-error, one-worker, 10,000 MiB fresh invocation. The inherited namespace excludes every owned root. Recorded inherited and fresh output hashes must agree with each import receipt wherever those paths occur. The audit must import the freshly compiled output of each of the two implementation owners.

The wrapper requires the pinned record parser to pass, and its resulting status still requires a separate mathematical review of the complete actual theorem types and definition bodies. Its successful result describes the rehashing of original readable text and the consistency of producer-reported binary hashes. It does not claim that hosted output/import binaries were independently downloaded, rehashed, or replayed. It does not turn the existence of the verifier into a completed workflow result.

## Scope and next acceptance step

No concrete acceptance-scope or path-binding defect was found in this specialization. The current report establishes readiness to inspect the intended original readable artifact when it exists. Acceptance still requires running these checks against that artifact, reading the full actual mathematical contracts, and reporting the actual run outcome with its immutable identities. The contribution action remains **Open**. No production source, controller, manifest, workflow, cache, compiler process, or hosted job was changed by this review.
