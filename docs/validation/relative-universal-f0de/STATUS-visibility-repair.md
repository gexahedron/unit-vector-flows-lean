# Visibility repair checkpoint

The current proof trial is `d2755c0c92e57565419fd87610e7736228d4597c`, dedicated common-fresh run [48547534492](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48547534492), job `149155547106`, attempt 1. It is running at this checkpoint. No successful seven-origin build or Audit is asserted.

The previous exact `0ef1a49f` trial passed 43 roots, failed `RetainedCoefficients`, and blocked Audit. Its complete original source/output/cache bindings and the whole 6,153,687-byte consumer log are preserved here. The log is stored as deterministic gzip with an exact decompression receipt; this is not publication of the entire failed compiler archive.

The cause of the class-resolution failures is now pinned to Lean's public/private visibility mechanism: `SynthInstance.lean` excludes private constant instances while the environment is exporting. The public packet fields and exposed section definition could not use three private canonical local instances, although those instance declarations compiled in their own bodies. Their notation-printing errors were secondary diagnostics.

The new source changes exactly three `private local instance` modifiers to `public local instance`. Reversing those changes recovers the failed source byte for byte. Instance types and bodies, imports, norms, packet fields, the literal section map, theorem statements and proofs are unchanged. Both root and independent referee verified the exact candidate and the pinned compiler mechanism. The immutable source-trial records in `checkpoint-20261210/source-trials/d2755c0c/` are not compiler acceptance.

The unchanged Audit still requires seven implementation origins, 24 full public types, the packet constructor type and the literal section-definition body. Its full actual-origin scan includes the now-public helper definitions automatically; no audit relaxation is made. Recursive axiom and private/generated declaration checks remain in force.

The accepted six-module core and its original archive remain intact under `original-artifacts/`. Its separate publication now also has the independent receipt readback. The original moving cylindrical scope and both same-section conditional attachments remain as documented; the broader compact fixed-boundary supplier is not supplied.

The paused blueprint publisher is saved only as an unfinished, disabled draft under `checkpoint-20261210/blueprint-publisher-paused-after-0ef/`. Its workflow is documentation, not an active workflow file. Acceptance, controller binding and final source mapping are unavailable inputs. A future completed adapter still needs exact-source review, actual seven-origin acceptance, a concrete immutable request, the unchanged ordinary blueprint build and final output review.

A one-use scheduling release cancelled the redundant generic d275 job before any worker or step was allocated. The dedicated proof run was unaffected. This operation supplies neither compiler progress nor a checkpoint, and it is not represented as a passed CI check.

Main, the manuscript, the live blueprint and PR draft status are unchanged by this documentation checkpoint. Latest inspected main remains `5407699b`; final integration must refresh and preserve all subsequent peer changes.
