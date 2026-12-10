# Authenticated v8 compiler feedback

This packet records [run 48483109978, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48483109978), job `148935308769`, on exact proof source `2e643d5d167c11de370b4cca5cc3dbfd63384245`. Its isolated, never-merge helper was `a40ff3b9acaebe232d382e1533e3ddc200f11928` in PR #206. The workflow concluded **failure** after preserving all diagnostics and the combined native checkpoint.

## Actual progress and remaining failures

All eleven bounded dependency stages passed: **64 explicitly allowed project targets**, each stage preceded by its complete successful no-build outside-boundary check. The new twenty-parent stage passed in approximately 170 seconds. The complete non-owned import boundary also passed. These are native incremental checks; they do not assert that every dependency was freshly recompiled.

For the fifteen owned implementation roots, **nine incremental checks passed, two failed and four were blocked downstream**. The passing roots were `NativeRelativeContinuationSectionMovingAttachment`, `CertifiedTransfer`, `IdentityNative`, `ReferenceGauge`, `ReferenceReadout`, `ReferenceRadius`, `SameTube`, `MovingIdentity` and `ReferenceMoving`.

The exact remaining compiler failures were:

| Root | Actual feedback |
| --- | --- |
| `CertifiedIdentity` | An unused-section-variable warning at line 73 and a line-145 mismatch between the continuation residual evaluated on a shrunken tube's map and the original map. The compiler reported the `StripValueTube.map` definition as unexposed. |
| `ReferenceGeometry` | Parser errors at lines 151 and 165: an unexpected `:=` token where an expression delimiter or type annotation was expected. |

The four downstream blocks were `CertifiedMovingIdentity`, `ReferenceAdoption`, `SelectedIdentityAdoption` and `NativeRelativeContinuationSectionMovingSelectedAttachment`.

**The full fresh check, Audit and runtime evidence verifier did not run. The blueprint action remains Open.** All guarded source, configuration and compiler inputs remained stable. The current contribution at this source contains fifteen implementation origins, eighty-one public heads and eleven expanded definitions. These results are exact to `2e643d5d`; any later repairs require their own source-pinned checks.

`summary.json` contains the exact result, while `selected/proof-evidence/guard.json` and the raw logs preserve the compiler evidence. The guard is byte-identical to `status/guard.json`, with SHA256 `287580e6b8eca97256c6cd43a87a1614460b176ada4c9fbd68ba28c732147f54`.

## Complete small-artifact authentication

Both small ZIPs were fully downloaded and SHA256-verified against authenticated GitHub artifact metadata before extraction. Member paths, sizes and CRCs were checked, and every selected member was hashed. All seventy-one guard-bound build logs, plans and no-build probe logs were independently rehashed. All eighty guarded source Git blobs match the exact published helper control.

| Artifact | ID | ZIP bytes | SHA256 |
| --- | --- | ---: | --- |
| Bounded compiler diagnostics | `16373075226` | 4,960,356 | `faaaec014001122569f7dc9f45fcfb69362a3cc8c6fdbf7bb67b7edc55615c6f` |
| Checkpoint status and exact guard | `16373070856` | 16,446 | `26a5df9c33b6a0a338fee111ab487c7367001fe2d4e292a7cf4d8eef23a12d59` |
| Combined common native checkpoint | `16373070850` | 3,636,607,534 | `1bc9e03179de4d00fa9bc11cca52327281652d8180f482ce25eea62751fb8c80` |

The native checkpoint was **not downloaded locally**. The fully authenticated status ZIP reports an inner `checkpoint.tar.gz` of 3,636,607,176 bytes, SHA256 `f97ffe5712c7cf2e05cdf3c480975408fb07a61dfb4411a99f60e32a3d3a4441`, containing 102,078 files. Any later restore must verify complete outer and inner bytes plus the embedded source/compiler/producer marker through the unchanged common controller. This checkpoint preserves dependency progress only.

The diagnostic ZIP has 164 JSON/log members. This packet retains 163 verbatim and records hashes for all 164. The one large donor file-hash map remains in the original authenticated artifact. Its clearly marked derived summary here retains source/compiler/producer fields, original member size and SHA256 digest, and file count. That summary does not replace the original marker during restoration.

`transport-receipt.json` distinguishes complete ZIP verification, exact retained members, the omitted large map and native bytes not downloaded. `run.json`, `jobs.json`, `artifacts.json` and `job.log` preserve the producer metadata and hosted job log. `published-control.json` and `published-helper.json` bind the source and reviewed helper. `files-sha256.json` hashes every payload file except the manifest itself.

No compiler binary, toolchain overlay, strict proof output or native cache payload is included here. Successful transport, cache admission and incremental checks do not substitute for full fresh compilation, exhaustive audit reconciliation or independent mathematical acceptance.
