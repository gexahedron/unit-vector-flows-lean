# Equation57 compressed-archive resource adjustment

## Purpose and authority

The actual Equation consumer run 48515976086, receiving job 149046026163, downloaded its pinned original checkpoint and completed the unchanged receiver. Its saved full log `ca9ed5145552af518b1bee30a2d215573bafd802` then records the helper's 16 MiB compressed-archive guard failure. That helper did not print the measured size. The parent explicitly authorized only Equation57's cap to increase to 32 MiB, with a visible pre-guard measurement and retained complete evidence. The actual producer-selected archive size remains unobserved here; this review does not assert it fits the new cap.

## Exact source delta

Complete machine-readable replacements and original/candidate byte bindings: `cd0ac2099b078e08b442e5cc8d7e753f95d5eb2a`. Reversing all 15 replacement operations gives each exact base body. The only production candidates are:

| Component | Exact base Git blob | Candidate Git blob | Candidate SHA-256 |
|---|---|---|---|
| hosted-source-transport-440d.py | 10d4ffde45ffb7173161cfac04ecf8aba22aed97 | f195ffebb1a3ee8c153083ab26b2f6ce13e1eee7 | d780c697c4edaf9487bb6031ab555b8d9dcaf43f1dc38adc950224d8bc2c9667 |
| hosted-source-parser-440d.js | ffa1726d9a2c4fb05658b741bac0b1d38eba098d | eecd7a4f7db2684acddad3b98ead6f30a49737d4 | e28ae0fa3c4026c6b107f9b8998b5433907c18223a77a0d6ebced120e7c362fe |
| root-source-archive-440d.js | 244ea3928e9375afb65c1f3e66d190092cfebf82 | 7e33545c4a4885cc5174887f24a6674ff4649bfb | 98833f148f5629208e46e0aec9be4dd5054945cfb9dbba93786c697bfeec8d81 |
| lean-ci-source-receive-440d.yml | ade1b83438eb16b0494481e5a6749bd66181343a | 427cd5d69c724d83c2e1d563813e0ff0d16f6331 | 52a45321bb6bdbbb80018f074abe3f61fb6e0c6bb9683d1d4919d6fca4e4737e |

The Python helper has a closed Equation57=33,554,432 / Coherent12=16,777,216 byte map. It prints one flushed `JAIN440D_ARCHIVE_SIZE` JSON record containing the pinned scope, measured compressed bytes, and selected cap before testing the bound. This diagnostic is outside the export payload; it does not replace or relax the existing payload anchors.

The parser and root verifier choose the cap from their independently supplied, already validated scope. Their Base64 decoders retain 16 MiB by default and accept only the two reviewed 16/32 MiB limits. The conservative encoded-length guard scales consistently, while the decoded-byte bound remains decisive. Root helper SHA-256 and the workflow's two exact helper Git checks follow the new helper bytes.

The receiver `4558461c149b15609297e9144af930476c33e9e0` remains byte-for-byte unchanged. The source-name sets, root/log/facet counts, full ZIP and inventory verification, provider and runtime identity predicates, compiler/configuration receipts, exact original-body joins, tar/PAX/gzip checks, lossless JSON parser, 32-part ceiling, 2,490,000 weighted-byte per-part budget, 256 MiB selected-byte bound and source-defined streamed tar expansion bound are unchanged. The official pako bundle and licenses are unchanged. Native V2 is unchanged.

Existing consumers using helper `10d4ffde45ffb7173161cfac04ecf8aba22aed97` remain paired with their original root verifier `244ea3928e9375afb65c1f3e66d190092cfebf82`. The new root deliberately requires the new helper hash. There is no cross-version fallback.

## Executed evidence

Full execution receipt: `773714d2acf351abc1a724270c6fba797ce5058b`. It retains exact complete output text plus independent log blob/size/hash bindings and the exact scripts/components used. Python 3.12.16 and Node v24.22.3 actually executed in the available scratch runtime. This author did not claim a separate functions.exec V8 rerun.

The original receiver suite passed all nine methods, retaining malformed path/hash/archive/scope, progress-only, no-replace, ZIP64 and strict HTTP-range checks. Both helper and parser selftests passed. Both original small full-pipeline tests passed with every record/log/facet and original checkpoint body retained, 15 negative cases per scope, and exact integer-token preservation. Their three existing test sources are unchanged.

A separate deterministic fixture puts 17,891,328 bytes from Python `Random(0x440D).randbytes` into one original private facet and rebuilds the original receipt, inventory, provider and outer-archive hashes. Its bytes have SHA-256 `4a52de364f58bdcf0b0312dd351c264f0a0760af42b567527a63ef372e381557`.

* Equation57's actual generated compressed archive is 18,002,428 bytes: greater than 16 MiB and below 32 MiB. Actual receiver → helper prepare/emit → parser → pinned root verifier passed in 11 parts, with all 57 logs, 342 facets, 410 regular members and the original checkpoint/large facet/archive bytes verified.
* Coherent12's compressed archive is 17,915,729 bytes. The actual helper rejected it after printing the measured size and 16 MiB cap, with no READY marker or transport report. Explicitly test-only complete over-limit frames and recovered-input construction then exercised the independent parser and root limits; both rejected it. This test bypass is confined to the test script and supplies no accepted evidence.
* The root's Equation32 upper bound, the decoder's retained default16 bound, and an unknown24 bound also rejected. The large fixture does not cause omission of any log or facet.

## Limits and disposition

All candidate/test/log blobs were read back byte-for-byte. No branch or ref, workflow activation, source action status, Lean code, producer plan, permissions or token settings changed. No real artifact was downloaded in this task. Synthetic test success proves the resource-bound implementation works on the exercised bytes; it does not establish a real consumer or mathematical acceptance. Any real archive above32 MiB, selected output above the unchanged limit, or payload above32 parts must still fail closed with its actual measurement available for a separate resource review.
