# Local continuation parameter Fredholmness: proof and publication evidence

This record concerns `continuation-analysis--parameter-fredholm`, **Prove the full parameter derivative Fredholm**, in paper §3.1. The accepted result keeps the relative perturbation parameter fixed and proves Fredholmness in the original weighted state variable together with the actual real homotopy parameter.

## Exact scope

The construction uses the original weighted W1,4 completion and L4 residual coordinates, original admissible weight, full chords and endpoints, selected regular members, moving boundary tracks, and retained local regions. It identifies the full principal and zeroth-order state derivative with the native continuation operator. The actual geometric parameter contribution includes the moving-boundary variation.

All nine retained cases are covered: ordinary, physical compact, final compact, ordinary-to-incoming, incoming-to-ordinary, selected compact, ordinary-to-selected-incoming, selected-incoming-to-ordinary, and selected moving. Compact cases include the abstract Fredholm index increase by one when the real homotopy direction is added.

The positive-neck argument constructs one retained coefficient packet from the same local data and uses that packet's own derivative in its surjectivity consumer. The active zero-neck selector retains its original regularity certificate and receives the constructed state-Fredholm certificate. The terminal factories construct the required certificates; no new terminal Fredholm assumption is introduced.

The full emitted contracts and original hypotheses are recorded in the [mathematical acceptance](https://github.com/gexahedron/unit-vector-flows-lean/blob/2410b4c2126bff2a49a192c826f2ace395ffe62a/docs/validation/relative-continuation-fredholm-23c584/actual-a1d-mathematical-acceptance/accepted-mathematical-review.json). The proof source is [5c2b6c83](https://github.com/gexahedron/unit-vector-flows-lean/commit/5c2b6c836dd548fc1d7125d48ca10e27bcd769c8).

## Dependency correction and remaining atlas work

The completed native/relative-boundary atlas remains the separate Open action `continuation-analysis--parameter-sections`. Its completed zero correspondence and overlaps are not established by this change.

The local section factories used in this proof are already constructed independently of that completed atlas. The reviewed blueprint revision therefore puts the local Fredholm action before the atlas, and adds the atlas explicitly to each of the three immediate downstream consumers that must retain it. Only the Fredholm action loses the atlas prerequisite; the atlas gains the local supplier, and every other action keeps its previous ancestor set.

This is the [accepted five-record factorization](https://github.com/gexahedron/unit-vector-flows-lean/commit/90fece37dcd664940b8347fd736a8891d02833a5). All original statements, hypotheses, titles and peer statuses remain unchanged. The paper's local analytic statement needs no change.

## Active blueprint result

Relative to reviewed main `3457495a14692575cef443df1410c23c4cba1e09`:

| Measure | Before | Accepted publication |
|---|---:|---:|
| Formalized actions | 607 | 608 |
| Open actions | 62 | 61 |
| Conditional actions | 1 | 1 |
| Total active actions | 670 | 670 |
| Dependency arrows | 1620 | 1624 |

Only the Fredholm action changes status. The five-record structural revision adds five arrows and removes one. The two relevant nodes exchange their vertical positions; the other 668 node positions and all 1612 nonincident arrow subtrees are preserved. Complete native geometry checks pass.

## Validation

The [fresh Lean run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48696852128) compiled all 43 affected roots: 37 implementations and 6 audits. The compilation reused verified unchanged dependencies. Independent review checked 70 required records, 67 distinct declaration heads, three complete definition bodies, all nine cases, fresh-output provenance, the dependency closure and recursive axioms. The recursive axiom audit permits only the standard Lean axioms propext, Classical.choice and Quot.sound.

The [native materialization run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48722629234) passed all 62 focused tests, the unchanged blueprint builder, the full comparison and native geometry. The [independent replay](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48724100888) authenticated all 20 archive members and 19 payload files, totaling 23,186,837 bytes, and reproduced the original comparison receipt byte-for-byte.

The complete catalogue is 3,374,436 bytes, SHA256 `24c3fcb679741666a87ab389eb97e3b75f247248182d919e0157952f03c1b04a`, Git blob `3b43676331b0bacbe02f293cfe468d64b607f31e`. The exact native artifact is 16491051290 and the complete manifest SHA256 is `bc3ca635c9c4cbd73e4e67a6cbf30447e3001d11c204874cada9987c5d320f6d`.

The complete original replay receipts are preserved at [9915e243](https://github.com/gexahedron/unit-vector-flows-lean/commit/9915e2436a572a2c3511f49f1f83c51f5fbf6c93), with the separate [accepted candidate judgment](https://github.com/gexahedron/unit-vector-flows-lean/commit/f38005eb046d8d4f51eb3c249d4b5d5d22bf624e).

## Native publication and integration

The successful [native publication run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48726197703) created commit [971a93bd](https://github.com/gexahedron/unit-vector-flows-lean/commit/971a93bd629794853fb9fd20119f154987c52811), a sole child of the reviewed integration seed. Its genuine [publication receipt](https://github.com/gexahedron/unit-vector-flows-lean/blob/80a3b344cef929d5c1f38a82759a4e6832bb4a8d/docs/validation/relative-continuation-fredholm-23c584/publication-preparation/native-publication-success-c282bfa3/publication-receipt.json) is 9,130 bytes, SHA256 `d87b6a9acceeb517888b2a7c91ae9026e0aa9c957aca44ce52ae32f57f7c7beb`. The direct branch readback and independent complete Git-tree comparison match all nineteen approved paths, modes, sizes and blob identities; all other entries are preserved.

[PR #256](https://github.com/gexahedron/unit-vector-flows-lean/pull/256) integrates the proof, exact generated blueprint and complete evidence. The final integration preserves every published Lean and blueprint output. It adds the complete evidence and the reviewed one-line publisher staging correction, together with the corresponding inactive template identity updates. The correction stages only the already authenticated file list despite repository ignore patterns; all complete-tree and pre-push checks remain unchanged.

This result concerns the local fixed-relative-parameter Fredholm contract. The completed atlas and overlaps, a global continuous selector, a numerical Maslov-index formula, and the whole Jain theorem remain outside this action's result.
