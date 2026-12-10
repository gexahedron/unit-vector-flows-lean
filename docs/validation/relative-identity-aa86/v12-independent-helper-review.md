# Independent V12 helper and source-binding review

## Decision and publication boundary

The exact final V12 helper candidate passed independent source, transport and gate review. Root reviewed the same delta and explicitly authorized publication after this independent check, with the previous helper commit as the required lease. This review grants no compiler, Audit or mathematical acceptance.

Proof source: `2c4efc30e1ae9765bc23910c353b79ac030068a8`. Published tree: `f35874ba5324d0b60a6000e2797a6c787545d8d6`. Sole parent: `a14704f62ecdfda050ceb353c2e7cb522b1807fe`. I checked the public commit metadata directly.

The actual helper is `598cf3b8d506dd5650deeb7a915e4310aa7c6e15`, tree `9e40c8ad71c4e3107d8b95282bb27c61b6ddd7d2`, with sole parent `a3ecbd7f68e1eba60a8191106835eb4cce33920a`. I independently verified its complete one-commit, four-file comparison against that parent: exactly the four reviewed changed blobs are present, and the checker is unchanged.

I also independently checked [run 48512621902](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48512621902), attempt 1, job 149034467693 (`bounded-check`), including helper, push event, branch, workflow and both repository identities. At this review the run and job are queued, with no conclusion. No current-source compiler result is asserted.


## Exact helper files and delta

I fetched the five unreferenced final blobs independently, recomputed their full UTF-8 lengths, Git blob identities and SHA256s, and matched the frozen final binding manifest, SHA256 `9f098912ebc234ee2b6e62eb9d23b74e892cb0c8aaa3a857b0c8af3f2bcf8c63`.

| File | Git blob | SHA256 |
| --- | --- | --- |
| exporter | `31f796ebc551e48d93b8115f3e736ca28f61245f` | `b92a5e2b600d570218cf9c90626a440da52532f5c0f87c84d1b6a53934f56f02` |
| checker | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| workflow | `0898888efea6eb6383852847aa7c4cee748f30fa` | `0ea18691ba0e8951d2f2fbfe2b61dcf2e89af6ef95584c4edb6ff57640184ec7` |
| control | `ec7ae2713b2044a6dc890999c4ef3231ac2db59d` | `c4133903cb941767e0b4c96694db56c7029ca486c82395c683921003fc6872b0` |
| docs | `5c1193ef1283de033c68dc51060243a0f02859bd` | `46bba74e5bac6616f256bcd79ac63becca7397221764a0122129a9695f36b720` |

The checker is byte-identical to V11. I reconstructed the exporter from the preceding reviewed text using only the target-source pin, authenticated V11-donor constants, donor artifact name and explanatory comment. The result equals the final exporter byte for byte. The workflow changes only its proof checkout ref and restore-step title.

The entire parsed control object equals an independently constructed expected delta: target proof pin, one ReferenceAdoption source blob, one inventory binding, exporter/workflow blob identities, and the exact donor/provenance fields. No other control field changes. The documentation preserves the failed historical donor outcome and the unchanged acceptance boundary.

## Immutable source and configuration binding

I independently read all **90 guarded input blobs from the exact published tree**, recomputing their Git blob identities and content SHA256s. All **80 Lean source records and direct import lists** match, including project and nonproject imports. All five configuration/controller hashes, four verification-input pairs and the contribution match.

The only changed guarded inputs relative to a14704f6 are ReferenceAdoption and its inventory hash. The source is exact reviewed candidate SHA256 `aad301b3a4b15f5f5ebfab84e6c4bb3ab888e3ad15c5ab15a1fc483f283d7f25`, Git blob `9ff6396c799bc5c481a6bd663c2d8cbf8791465a`. Its source-only mathematical review is preserved separately; this binding check does not repeat that review or claim successful elaboration.

Inventory: Git blob `22780b3cfcc93d5f073e203b776a75c3ec3e44da`, SHA256 `bceffe4e0e624b0e48775028a7d333a77993fffcb7a58d66f27e6a31de80c988`. Public/definition arrays remain **15 implementation origins, 81 public heads and 11 expanded definitions**.

The contribution remains blob `06ba44ff062aabec7db22563447712e26e6e7fc7`. Audit remains blob `6664dbc28423c139bb6482b66301864b699f232e`, SHA256 `9e905e85bbcff00068bafe0122995ea00dea9f99715c9ab56109d093c30a3568`. The runtime verifier remains blob `06a572208f9f40468a1ad57f1d266259138f54df`, SHA256 `e0a13982bfaa840445fb3827168d15bdeb8f6a3c305b903f2afbec82a3b04f9e`.

No mutable working-directory source is used in place of the immutable tree. No broader main, paper or blueprint refresh was performed by this binding review.

## Authenticated V11 donor

The sole donor is run **48507908824**, attempt 1, helper `a3ecbd7f68e1eba60a8191106835eb4cce33920a`, proof `a14704f62ecdfda050ceb353c2e7cb522b1807fe`. It completed with failure: all 64 dependency targets and the complete external boundary passed; twelve owned roots passed, ReferenceAdoption failed and two downstream roots were blocked. No full fresh run, Audit or runtime acceptance verifier ran.

| Layer | Binding |
| --- | --- |
| Native artifact | 16386625122 |
| Outer ZIP | 3,638,976,409 bytes; SHA256 `ee39d3fb4cc79037e154d9eef61513fdaa6e28b3e18a89a45a0f9e81301f469d` |
| Inner checkpoint | 3,638,976,051 bytes; SHA256 `e03ea792ac50583269a568170bec24f5d6c6139601bc6fa8bb617d62d9fec8c8` |
| Recorded membership | 102,107 files |

These pins agree with independently checked live artifact metadata and the fully authenticated small diagnostic/status ZIPs. Their matching guards, all 80 source bindings, 171 required bodies and 24 common receipts were reviewed separately. The large native archive was not downloaded or admitted locally.

The runner must still authenticate full outer/inner bytes, exact membership, producer/source marker and compiler/platform/configuration through the unchanged common restorer. Recorded metadata alone does not admit a cache or accept the repaired proof.

Compiler identity remains official Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, ABI `46bc52e7df9951794fac271d46a5013a`.

## Unchanged gates

The eleven dependency stages remain 5, 16, 8, six individual 1-root stages, 9 and 20: **64 explicit targets**, with complete outside-import no-build guards. An outside miss blocks the stage and never promotes an inferred cold dependency.

Each owned root retains its complete direct-import guard before its explicit common-controller incremental build. Independent later diagnostics remain possible after a failure. Only **all fifteen successful owned roots plus the complete non-owned boundary** permit the common full fresh run on exactly **fifteen implementations and Audit**.

The unchanged pinned runtime verifier runs only after full fresh success, while the original compiler/output paths remain available. It does not replace independent exhaustive Audit reconciliation or original-contract review. Warnings as errors, resource limits, timeout cleanup, source stability, common controllers and narrow diagnostic uploads remain unchanged.

The original same-packet identity contract and all mathematical prerequisites are preserved. No action status is promoted by this review. The identity action remains Open until actual complete fresh, Audit, runtime and independent evidence/contract acceptance.
