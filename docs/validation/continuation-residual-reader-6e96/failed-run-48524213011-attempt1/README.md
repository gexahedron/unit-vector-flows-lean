# Residual reader: reproduced compiler repair

The source at parent `2a7ff96c61da7a23836c93b6dba507154f5fedbf` failed the incremental stage of [run 48524213011, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48524213011). Its original 35,896-byte compiler log is preserved unchanged here, together with every original readable-packet source, pin, plan, summary and index. The job and workflow both concluded **failure**. Fresh owned-root checks and the exhaustive audit never ran, and this checkpoint grants no proof acceptance.

## Exact source change

Lean left the first argument of `le_max_right _ _` unconstrained in an untyped intermediate inequality, reporting `max ?m BD`. The intended bound was already `max 0 BD`. The repair makes just that argument explicit: `le_max_right 0 BD`.

The original log also reported that the finite-dimensional ambient instance is unused in `preglue_zeroth_vertical_eq_ambientResidual`. A theorem-local `linter.unusedSectionVars` annotation retains the existing public instance contract. It applies to that one theorem only; the unchanged common driver still treats all remaining warnings as errors. All six reader theorem headers, both definitions, every hypothesis and conclusion, and the original three-root audit manifest remain unchanged.

The repaired owner has SHA256 `28543e7d943377a45b724f55a79eddfca549304b4055f72e95e3c82b469303bb`. Root and the independent reviewer each checked that reversing the two listed edits exactly recovers the original artifact source, SHA256 `34e4a9478a728c04354b123b8cdf80eebd41cc19627e949a0be40c52c428ae4e`. This is a source/delta review against an observed compiler error; successful compilation still requires a retry.

## Preserved progress

The failed run successfully saved its branch-local incremental cache under the literal key recorded in `REPAIR.json`, then packaged and uploaded its checkpoint. The original completed job log independently confirms that key. The next controlled retry may reuse this same-branch progress after exact producer/cache admission. It must freshly compile the same two implementation modules and audit.

The full 3.25 GB checkpoint is recorded by its public metadata only and was not downloaded or independently rehashed. The small readable artifact ZIP was retrieved and verified. `readable/` reconstructs its complete original file payload; the ZIP container is not included here. The full action remains Open.
