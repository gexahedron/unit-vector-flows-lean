# Independent V10 helper and source binding review

## Decision and observed run

I approved publication and launch of the exact reviewed helper for proof source `8b58ed06c72d5c2501f7f0242c073159b252b9b2`, tree `830a79c91aae950cd1801016cec8f0079854f940`. This is approval of the bounded validation procedure and its immutable inputs, not proof acceptance.

The actual published helper is `0ba55633c6a0800fc04736e062da31072be6d426`, tree `928e00a988e07257844c3f163a2eb7d4b9b9c2bf`, parent `c5749c6cb565e6c0c1a39fd72fc51c468b651efb`. I independently verified its commit/tree/parent and exact four-file delta; the fifth reviewed file, the checker, is unchanged.

The actual [run 48499944792](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48499944792) is attempt 1, job 148991467608 (bounded-check), observed queued. Its push event, workflow path, helper branch, helper commit and repository/head-repository identities match the approved candidate. There was no V10 compiler result at this review.

## Exact reviewed files

I fetched each unreferenced candidate blob independently and recomputed its Git blob identity, UTF-8 length and SHA256 before launch. The publication comparison matches these identities.

| File | Git blob | SHA256 |
| --- | --- | --- |
| Exporter | `2c20da6674e4f167f74b6e13546f40dbcc116d00` | `8088011a6ed8766d032700e7b477b64dca392c09bbd1649cf4907b19e4aaddd4` |
| Checker | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| Workflow | `e2f94b69e375004e3557e29ca3c3ccc474fcc6c6` | `b0b872e0d7054d3c06ea4193792496bb5c4c36040df3b7d4dccde40796d45a73` |
| Control | `122546448ca08a48304d658ca15b3635aa6906c5` | `a9117d959bf340949368947a9b55474e6d5fa7c23c64382503d9d8e95d9a5d11` |
| Helper documentation | `9605a65472b2baa21013ca0511a31326437cd85f` | `53ea618936bb4cbedf7ba332a673fbdc32caae53fe8c74a35abb2972e6db3217` |

The exporter differs from the preceding reviewed version only in the target proof pin, the authenticated V9 donor constants, the exact donor artifact name and one version comment. The workflow changes only its proof checkout ref and restore-step title. The checker is byte-identical. All executable cache, build, timeout, cleanup, upload and acceptance logic is unchanged.

## Proof-source and inventory binding

The proof's complete API comparison from its CBC parent contains 197 paths, below GitHub's comparison truncation threshold. I matched every published Git blob to the independently reviewed overlay. The source changes from CBC are exactly the three reviewed diagnostic repairs. Relative to the last tested source `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`, there are four cumulative changed Lean records:

- CertifiedIdentity: four scoped-command ordering corrections and the explicit weighted-readout congruence proof.
- CertifiedMovingIdentity: its two scoped-command ordering corrections.
- ReferenceGeometry: the two scoped omissions named in the actual V9 warnings.
- ReferenceAdoption: CBC's already reviewed escaped record label.

I independently read all 80 final source files from the immutable published tree, recomputed every Git blob, and parsed every direct import list. All match the control; all import lists remain unchanged. The five configuration/controller hashes, four verification inputs and contribution blob also match the final tree. The control delta contains no unreviewed source, stage, limit or acceptance change.

The current public-inventory blob is `62e019bbf1d915728676f17537cf1f2dcd24e323`, SHA256 `acfc1db1df9897b0731e2a34a39f77727b751c8abe2d1b58b288d86fcb763094`. All fifteen implementation hashes match the inventory. The contribution remains `06ba44ff062aabec7db22563447712e26e6e7fc7`, with **15 implementation roots, 81 public heads, 11 expanded definitions and 16 full-fresh roots including Audit**. The Audit source, complete public-head/definition-body inventory, runtime verifier and shared controllers are unchanged.

## Exact donor and its limited meaning

The sole donor is the native checkpoint from V9 [run 48487997383, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48487997383), helper `c5749c6cb565e6c0c1a39fd72fc51c468b651efb`, source `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`, with the correctly recorded failed conclusion.

| Layer | Bytes | SHA256 |
| --- | ---: | --- |
| Native artifact 16376380162 ZIP | 3,637,418,638 | `10b580d82bd38187be5546edb519a135998e0397e26a85d0051436299a918c27` |
| Inner checkpoint archive | 3,637,418,280 | `34d928b0f5330c40e556864582f0fa4b98911b9547ef1b33abc4d853e4cde280` |

I independently verified the live outer metadata and the inner metadata in the authenticated complete small status ZIP. The large native archive was not downloaded or admitted locally. The unchanged runtime procedure must authenticate repository/run/attempt/branch/workflow/conclusion, both complete byte streams and digests, checkpoint membership, source/producer marker, compiler/platform/configuration identity, and common-restorer per-file checks before cache use.

The complete V9 diagnostic and status ZIPs were independently authenticated; all 80 source bindings, 159 required text bodies and 22 common receipts match. V9 passed all 64 allowed dependency targets and its complete external boundary, but had nine owned incremental passes, two failures and four blocked roots. It performed no full fresh build or Audit. This donor supplies reusable native progress only.

## Unchanged validation and acceptance gates

The dependency stage sizes remain **5, 16, 8, six separately guarded single targets, 9 and 20**, totaling 64. Every stage first requires its complete outside import set to pass the native no-build guard. A missing outside dependency blocks that stage; it does not expand the cold-build allowlist. Every owned root separately requires its complete direct-import guard before its one-root common-controller check.

Only successful incremental checks for all fifteen owned roots plus a complete non-owned boundary enable the common full fresh build on precisely those fifteen roots and Audit. The pinned runtime verifier runs only after that success, while the original paths remain available. Its consistency result still requires independent reconciliation of the complete declaration/type/body transcript and recursive axiom evidence, together with the original mathematical contract. Partial checks, cache restoration and native packing confer no proof acceptance.

## Independent corroboration of the offline reader

After this review, the separate read-only V9 reader completed successfully at commit `e361e861d9d3ef1dbf3fe5c927b14a1b5c46c801`, run 48494940542, job 148974784685. I independently fetched its complete decoded log (803,589 bytes; SHA256 `8661fc740c93b5026821f7aa28a6abd027af2f52c57329a23011816af0a15f5a`) and verified all 545 protocol events, 197 raw-byte chunks, 172 complete bodies, both complete member manifests, all 159 required bodies and the terminal complete marker. Both guards and both failing compiler logs equal the locally authenticated original ZIP bodies. This corroborates V9 transport; it does not change V9's failed result or supply any V10 compiler evidence.

The original identity-face action remains Open pending actual complete compiler/Audit evidence and independent acceptance. Its original parameter-sections prerequisite remains separately open.
