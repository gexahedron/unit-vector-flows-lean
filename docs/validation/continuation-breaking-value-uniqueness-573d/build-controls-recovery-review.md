# Recovered independent build-control review

This document records completed control reviews and observations from before the executor replacement. It does not recreate lost qualification inventories, compiler receipts, output artifacts, logs or complete elaborated-type transcripts. New evidence must be genuinely generated or recovered from an existing immutable published source.

## Reviewed controller identities

| Controller | SHA-256 |
| --- | --- |
| qualified_build.py | 62c3cb18a089725f8b412ff905472b7065b019957b513ce2ccfcf046fcb4252f |
| admit_diagnostic_dependencies.py | 8de44a78f86507b4fd9d1e31797b246d89e0dcce590832b51bfd2ca5dee574a3 |
| Original fresh_check.py | ee3c54eda26b45be7bf48699d0b82fd4235f8c490d487ab622f3ea82c2da87f1 |
| import_parser.py | 4d0664e724a84965106935d3045a5416c2e5f60f8eb0488fa5203db04937e39a |
| Reviewed fresh_check_seeded.py | c74868facd337f82eafc1a3f073eb3b771ab5eb4f36400fcbbeab4458bcedd71 |
| Reviewed invoke_seeded_common.py | 73ec0ddf5b316186b84ddcf620f6652928e3fcb29caffb61db153bd7b8ece06c |
| Repository tools/lean/ci.py | 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be |
| Repository tools/lean/local_ci.py | 860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28 |
| Repository tools/lean/lean_gate.py | 83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e |

The three common repository files were byte-compared with original main 3743428f and later with main 30dfdad5. They were unchanged. The official Lean compiler was identified by SHA-256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.

## Completed pre-replacement checks

The reviewer independently rehashed 11,372 qualified source files, checked 68,232 namespace facet targets and verified a coherent reused project closure of 3,082 modules, with zero mismatches. The remaining 8,290 entries were pinned external modules. Thirteen further nonowned project dependencies were freshly rebuilt in the private diagnostic namespace. Four candidate diagnostic donor entries were refused for import mismatches; no such entry was admitted.

The official-runtime qualification reported 18,209 verified members and 52 omitted static or auxiliary files. Qualification documents and their original full bytes are not reproduced here from these counts.

The older donor run 48236704589, attempt 1, was independently verified through GitHub as completed with failure, at workflow/head 3ff45b9f05951aacf3dc135c699414582e655c1d and proof snapshot 0ac9ed514b9c7d2f98629ae96fb9babfed430372. It supplies dependency progress only and is never represented as a successful whole-run proof check.

## Accepted storage-strategy substitution

The first outer checker copied inherited project facets across devices into a memory-backed filesystem. The reviewed seeded wrapper replaced that copy with exact qualified symlinks, retaining the unchanged common ci.py._strict_check_seeded implementation.

The complete five-root contribution plan remains authoritative. Each owned source is snapshotted against its plan digest. Every owned basename and companion output is excluded from the private seed and absence is asserted before any owned compilation. The original source-qualified graph and successful current diagnostic receipts must be present.

The wrapper records and verifies every admitted graph source, every selected external/project output facet, all official-runtime members and all namespace bindings before and after the common checker. It verifies private borrowed links against their exact physical targets and expected bytes, then removes only those inventoried links. Fresh owned outputs remain.

The unchanged common checker derives owned import order from the official compiler, blocks dependent roots after failure, uses warnings as errors, hashes actual imported companions before and after each compile, requires source stability and records actual compiler/command/source/output/log identities. Success requires all five planned roots. This is a manual source-qualified cache route; no native Lake dependency rebuild or whole-repository build is claimed.

The two new wrapper hashes above were independently reviewed before launch. The review accepted the control method, not any unfinished run.

## Audit reporter changes

All four implementation origins, private/generated declarations, 35 required public heads, the original constructor, 15 exact projections, 11 full contract definitions and the standard three recursive axioms remain mandatory.

The first audit repair distinguished six data projections from nine proof-valued theorem projections. It preserved all complete public types and definition bodies and additionally printed all nine proof projection bodies.

The next attempted emitter used IO.getStdout and flush. Official Lean source inspection showed that both run_cmd evaluation and the top-level command processor replace those streams with an in-memory buffer. Thus that change did not provide actual streaming. It was never accepted as a completed build.

The final independently reviewed source opens one operating-system /dev/stdout handle in append mode and flushes identical complete JSON rows. This avoids both isolated-stream buffers without truncating earlier bytes. All payloads, renderers, closed-expression checks, no-ellipsis checks, inventories and recursive axiom restrictions remain unchanged. Its exact source SHA-256 is 732abeac4885ad4ec64d962d9ba4cc1da78545e553993d509174fe10aaf98e88, genuinely reconstructed and hash-checked after the replacement.

## Evidence still required

No successful complete actual Audit transcript existed before the host was replaced. Preserve every recovered failed/interrupted attempt as such. Final acceptance requires all five successful stable current-source receipts, full actual-origin/type/contract output, source/output/log hash verification and independent original-contract review.

Complete qualification/runtime/controller/provenance material must accompany or be recoverable alongside an accepted checkpoint. Hash pointers alone do not restore lost artifact bytes. No synthetic receipt or reconstructed fulltype transcript may substitute for an actual compiler result.
