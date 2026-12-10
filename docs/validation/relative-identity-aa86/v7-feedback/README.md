# Authenticated v7 compiler feedback

This packet records diagnostic run [48471044711, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48471044711), job `148895032918`, on proof source `926aef7c6c9e6d21f839f3ea452992e6cf49e163`. Its isolated, never-merge helper was `1bafec5712a6074fa3ae9e6a49c12112fb463d0b` in PR #206. The run concluded **failure** after preserving diagnostics and native cache progress.

## Exact result and limits

All ten bounded dependency stages passed: 44 explicitly allowed dependency roots, with successful no-build checks of each complete outside boundary. Both authenticated donor restores also succeeded.

Of the fifteen current implementation roots, five incremental common-controller checks passed, five failed, and five were blocked by import boundaries. The passing roots were `IdentityNative`, `ReferenceGauge`, `ReferenceReadout`, `ReferenceRadius` and `SameTube`. These were incremental checks using qualified native cache entries, not a fresh validation of all owned output facets.

The five failures were:

| Root | Actual compiler feedback |
| --- | --- |
| `NativeRelativeContinuationSectionMovingAttachment` | An unused-section-variable warning was rejected by `--wfail`; the module otherwise compiled. |
| `CertifiedTransfer` | Deterministic elaboration timeouts, a missing normed-space instance and cascading declaration/field errors. |
| `MovingIdentity` | Section variables used only by proofs were unavailable, including `hReadout`, and subsequent equations could not elaborate. |
| `ReferenceGeometry` | Ambiguous `closedStrip`, unused-section-variable warnings and deterministic elaboration timeouts. |
| `ReferenceMoving` | Ambiguous `closedStrip` and an unsolved gauge-motion equation. |

The complete non-owned import boundary also failed. Its earliest missing or outdated modules were `CylindricalRegularity.Aligned.Interfaces`, `CylindricalFredholm.FamilySections`, `CylindricalRegularity.Stationary.ConstantModel`, `CobordismFixedBoundaryHilbertUniversalFromRegion` and `CobordismFixedBoundaryHilbertJointSectionAt`. No cold build was allowed for this unreviewed frontier.

**The full fresh check, Audit and runtime evidence verifier did not run. The blueprint action remains Open.** The guarded source, configuration and compiler inputs remained stable. `summary.json` and the raw `selected/proof-evidence/guard.json` give the exact result; the latter is byte-identical to `status/guard.json`.

## Transport authentication

Both small ZIPs were fully downloaded and SHA256-verified against authenticated GitHub artifact metadata before extraction. ZIP membership and CRC checks succeeded, and every retained raw member was hashed. All 66 build-log, plan and no-build probe hashes recorded in the source guard were independently recomputed from the recovered files.

| Artifact | ID | ZIP bytes | SHA256 |
| --- | --- | ---: | --- |
| Bounded compiler evidence | `16368740960` | 9,073,223 | `f59232d1a793bd4c0183ccbee18489832ac1d75a311fc0ac4743fef1bf8feec9` |
| Checkpoint status and guard | `16368133413` | 13,869 | `4fa1dd06118145d5f14157fef40cef6708ad95035f4b1a634c38c7504ad82f86` |
| Combined native checkpoint | `16368332923` | 3,622,348,019 | `89e2c6db73e6d6a2eb94c8d87b36591112abe5ed9c551f90b3660edbbf3a9268` |

The native checkpoint was **not downloaded locally**. Its authenticated packing report records an inner `checkpoint.tar.gz` of 3,622,347,661 bytes, SHA256 `db449b684b2f3fde1ddda2f12c3f8c6231edd6036504d092748a976d9f02209d`, and 101,889 files. Any later use must verify the whole outer and inner archives and embedded source/compiler/producer marker before the unchanged common restore admits it. The combined checkpoint records dependency progress only.

The diagnostic ZIP contains 153 JSON/log members. This packet preserves 151 verbatim. The two large donor `files_sha256` maps are retained in the original authenticated artifact; this packet instead includes clearly marked summaries preserving their source, compiler and producer fields, original member sizes and SHA256 digests, and file counts. These summaries are derived metadata, not replacements for the original marker during restoration.

`transport-receipt.json` distinguishes complete ZIP verification, recovered member checks, raw files retained here, omitted large maps and native bytes not downloaded. `artifacts.json`, `run.json`, `jobs.json` and `job.log` preserve the producer metadata and public hosted log. `published-control.json` is the exact reviewed helper control, and `published-helper.json` binds the helper publication. `files-sha256.json` hashes every payload file in this packet except that manifest itself.

## Proposed next dependency scope

`selected-allstrip-bounded-20.json` is a source-only follow-up proposal derived after this run. It identifies twenty acyclic descendants of the five observed missing modules and all thirty-six direct parents outside that proposed cohort. It was not part of this run and grants no compilation permission by itself. A later, separately reviewed helper must pin its exact source and require a complete live no-build outside-boundary guard before permitting those twenty existing modules. Any outside miss must block that cohort. This proposal does not assert that unseen ancestors are cached.

No compiler binary, toolchain overlay, strict proof output or native cache payload is included in this packet. No mathematical acceptance follows from successful transport or incremental cache checks.
