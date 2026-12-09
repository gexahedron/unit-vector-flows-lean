# Independent source review of the scoped diagnostic controller

## Reviewed revision

| Controller | SHA256 |
| --- | --- |
| `diagnostic_stage_v1.py` | `9e4eaa6731cb0213dd624e481372e6b6756741df00da1ef5c818d817101eccad` |
| `run_diagnostic_root_v1.py` | `3eaad85547ed48199e97cddbaf16857aa455decd4fd1c45c6dbfb4d50042e709` |

I read both complete sources and checked their exact hashes. They are a separate
diagnostic adaptation of the already reviewed staged dependency controller.
Execution is limited to a fresh own diagnostic directory and the two named roots,
OriginalContract followed by Audit, at proof source
`863f809080d7226119f55e3000227c1b39029333`. The expected OriginalContract source
SHA256 is `8b9248244b0c6eb111b0139de2d8b69837e560ea7779d0a8ced96509fd867b09`.

## Concrete staging correction

The first proposed stage looked for qualified dependencies in the preceding
common run's strict directory. The common gate had already removed its borrowed
links. I independently checked representative ledger entries and found absent
borrowed targets with their original recorded sources still present. That
preflight design would fail; it was not a reason to restore or modify old run
evidence.

The reviewed corrected revision validates ordinary dependencies in the existing
qualified namespace. It copies only the twelve byte-verified, source-identical
Geometry/NativeView facets from their passed records into a new diagnostic
overlay. Removed imported paths from those records are rebound only through the
immutable common borrowed-input ledger to the identical source and digest. The
actual files loaded from the overlay/qualified namespace are separately checked
and included in the before/after input inventory. Old common runs remain
read-only.

## Preserved checks and scope

Preparation binds the exact source, current Git bytes, compiler, configuration,
qualified dependencies, official runtime, previous successful reused-root
records, source/output/log/import hashes, controller code and native import
probe. The heavy qualification process exits before elaboration. The coordinator
keeps the private writer lock and shared single compiler slot, invokes the actual
compiler with warnings as errors and one thread, and records execution results.
Finalization checks unchanged input/control/controller bindings, the exit code,
all six output companions and fresh modification times.

The actual diagnostic calls must explicitly use a 2500 MiB memory limit: the
stage's reused-receipt checks require `-M2500`. The coordinator's generic default
is 3000 MiB, which would cause the later Audit preparation to reject a successful
OriginalContract receipt made with that default. This is a resource-command
consistency issue, not a mathematical assumption.

Receipts and outputs remain in the separate diagnostic directory. The scripts
do not update global accepted dependency receipts or earlier common-run files.
Their diagnostic controls, execution records and receipts explicitly record
`diagnostic_only=true` and `accepted=false`. Hash memo updates are bookkeeping,
not proof acceptance.

## Decision

The exact corrected version is suitable for the scoped local diagnostic run
with the explicit memory setting above. A successful result may supply useful
compiler diagnostics and a preview of actual audit rows. It does not satisfy
the final owned-root gate: the unchanged common workflow must subsequently
re-elaborate all four owned roots from the current source. Independent full raw
evidence, mathematical contract and final publication reviews remain required.
