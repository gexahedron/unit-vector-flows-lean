# Corrected hosted candidate: independent source-graph and receipt review

**Verdict: PASS within the factual review scope below.** The original candidate remains `pending-independent-acceptance`. This review does not grant coordinator acceptance, execute a proof compiler, stage publication, or apply metadata.

## Exact evidence and identities

| Role | Actual identity |
| --- | --- |
| Completed hosted run / attempt | `47659476237` / `1` |
| Provider artifact | `15993346865` |
| Actual hosted proof checkout | `11248a73024068183c228d8436dbe1ff88c0328b` |
| Helper checkout / provider head | `92c6f57ff72e9e412c42a6cfaafd4f860cc817ab` |
| PR merge-event identity | `e8f5e2e52916e403aaef3e31fab5e5ba6d676dae` |
| Recorded workflow identity | `e8f5e2e52916e403aaef3e31fab5e5ba6d676dae` |
| Current integration commit checked | `c383e5d0c572229fe334734c9f5b9a6004e9684f` |

The provider metadata binds the original ZIP to 16,809,784 bytes and SHA-256 `b2a94cb232207142828a3a158e2bf96b2f3e4bf0dfb34ae50ae8a761904afb90`; I independently rehashed those ZIP bytes. The candidate SHA-256 is `7d58d0e90075fe42ca47998249a084420d2371ea91c3315271358a03db2fb0e8`. The distinct helper, proof and merge-event identities remain intact. The newer integration commit is not represented as the hosted checkout.

## Actual graph and source conservation

The authenticated hosted closure contains **10,212 source modules: 1,913 project modules and 8,299 external-foundation modules**. I reconstructed its dependency order independently with a topological traversal, checked acyclicity, and checked that the thirteen actual targets reach the entire recorded source graph without omitted or extra nodes. Another 220 referenced built-in names lie outside that source-node graph and are bound to the exact compiler identity.

All 1,913 project source hashes were checked against framed immutable Git blob reads at proof `11248a...`, the authenticated hosted source inventory, the candidate's project-source inventory, and the current integration checkout's bytes. The three root configurations were checked the same way. The proof-to-integration Git diff has no intersection with those paths or the paper; the current paper remains SHA-256 `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453`.

Header assurance has two distinct components. The existing official `Lean.Elab.parseImports` comparison covers the original 1,751 project-node graph. Its ordered import names still agree, accounting explicitly for the one added `RetainedMemberEnergyIndex` import in Aligned. I also independently performed a bounded, comment-aware lexical inspection of **all 1,913 actual project headers**, including the additional 162, and matched every ordered import list to the recorded hosted graph. There was **no new execution of Lean's header parser for all 1,913 modules**; this review does not imply one. The actual hosted compilation itself consumed the source headers.

## Receipt and recursive replay reconstruction

Every one of the **1,913 project receipts** is a stable successful compiler receipt with matching before/after inputs, the expected source/compiler binding and six output-part names. I reconstructed every exact direct-input map from the node's source/configuration hashes, each direct child's source hash, and the child's recorded six-part artifact map. Each map agrees exactly with its original receipt. Project producer artifacts and the separately declared official external artifact inventory are kept distinct.

I independently recomputed the recursive source-DAG digests and reachable-source counts over the complete graph, using the original ordered imports, source bytes, package/root configurations, package options and compiler hash. The source-replay policy's changed-source set and seeds match the immutable baseline-to-proof Git blobs. Its **25 affected modules** exactly match the final replay rows; every row's certificate, original receipt path and receipt SHA-256 matches the reconstructed result.

Those 25 records have the following actual producer distribution:

| Producer run | Replay records |
| --- | ---: |
| Corrected current run `47659476237` | 13 |
| Earlier checkpoint run `47651804742` | 10 |
| Intermediate run `47655102145` | 2 |

The 12 earlier records retain their original producer identities and match the current source certificates; they are not described as newly compiled in the corrected run.

All **thirteen owned roots**, including corrected Aligned and Audit, have original strict success receipts from run `47659476237`, attempt 1. Their raw receipt hashes agree with the ZIP manifest, candidate and copied receipt bytes. They use the actual pinned Lean executable with `-j1`, `-M10000` and `-DwarningAsError=true`; their source-replay certificates agree before and after compilation. All thirteen invocation intervals lie within the actual validation interval, **2026-12-06 14:33:19.615783 UTC to 14:40:03.722807 UTC**. The accompanying JSON records each original receipt hash, certificate, invocation identity and duration.

## Limits and complementary reviews

The external foundation remains explicitly inherited: 8,299 official-cache modules and 49,794 recorded artifact parts. Reconstructing source/input hashes does not independently replay those inherited proof kernels. This review imports no local compiled artifact and starts no additional compiler.

The actual audit inventory hash is `eb1dea4ca2ed831916f9baa4ec7c185ff3576f6156687da6d04796ac3bc3fcdd`. Its candidate summary records 294 declarations, 175 actual private names, 12 origins, and 51 required public heads (46 theorems and five definitions), with exactly the standard three axioms. The parent and paper reviewer separately checked the complete actual audit and all 78 owned ZIP artifact bytes. The parent's complementary record is `hosted-evidence-47659476237-root-review.json`, SHA-256 `701c3ccc70db03c12d6a2a3c7d9a8908518f33ef8f6472940e022d672b664e1f`.

All 1,939 local files read by this check retained their fingerprints through completion; the integration HEAD and original candidate hash also remained unchanged. No acceptance flag, source file, helper, assembler output, staging output or tracked metadata was modified.

## Reproducible review records

- Executed read-only factual checker: `review_hosted_graph_47659476237.py`, SHA-256 `6debcd69e8c561499a4e78947038a8f8b94ef8fb6e0fc6a18ed73a32cd29d3fa`.
- Actual result with all thirteen receipt rows: `hosted-candidate-47659476237-graph-receipt-independent-review.json`, SHA-256 `afd075dd3810946950346aa8527dfc238e789af9a05d8ea69533cd2e25bc279f`.
- Prior official-header comparison, independently rehashed: `hosted-local-header-graph-review-47650057083.json`, SHA-256 `f139bd2fec29096075ae5863b6a5d61a05fca52b4d2fe5cdbabc77d0178eb183`.
- Prior additional-header source plan, independently rehashed: `retained-member-energy-index-static-closure-review-58474e6a.json`, SHA-256 `26d781e6cd3285e9370596411615b9fe36178d434972187c9e29a2976229e2c4`.

This is the completed graph/receipt review of the actual evidence packet. Final approval, source/paper referee binding, publication and integration remain the coordinator's separate actions.
