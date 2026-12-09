# Independent artifact review procedure

Action: `face-pregluing--disc-coherent-smooth-recovery`.

Reviewer: independent `correction_bound_audit` subagent, 9 December 2026.

**This is a receiver procedure, not an acceptance result. No successful final compiler or audit output has been reviewed.** The mathematical source review and its exact fingerprints are recorded separately in `source-review.md`. Later compiler-driven source changes must be re-reviewed and fingerprinted before applying this procedure.

## Accepted evidence shapes

The preferred producer is the unchanged repository workflow `.github/workflows/lean-ci.yml` and `tools/lean/ci.py`, using the pinned toolchain and the contribution manifest. Its actual checkpoint schema is `jain-lean-checkpoint-v1`. The relevant records are:

| Record | What it establishes, subject to byte verification |
| --- | --- |
| `checkpoint.json` | Compiler/platform/configuration identity, producer run and attempt, source commit, complete archive member hashes |
| `runs/<run>/plan.json` | Exact requested roots, audits, action and source hashes |
| `runs/<run>/summary.json` | Build identity, copied plan, final status and exit code |
| `runs/<run>/strict-inherited.json` | The fresh namespace's borrowed artifacts, their hashes and stability |
| `runs/<run>/strict-results.json` | Per-root strict command, source/import/output/log hashes, status and input stability |
| `runs/<run>/logs/<module>.log` | Actual compiler diagnostics and the executed audit transcript |
| `runs/<run>/strict/<module-path>.*` | Actual freshly generated output companions |

For task-local adapter evidence, `method.json`, `completion.json`, qualification inventories and original receipts supplement the same common `strict-results.json` schema. The adapter's own `acceptance` labels explicitly grant no mathematical acceptance. A successful intermediate dependency build is not a substitute for the final seven-root check.

## Receipt and source binding

1. Authenticate the repository, workflow path, producer run, attempt and exact checkout SHA from the producer's run information. A PR merge checkout and its branch head can differ; record the actual checkout SHA and compare the reviewed proof bytes explicitly. Do not equate an earlier draft's successful result with a later draft.
2. Verify the archive's published SHA256, complete member inventory and member hashes. Reject duplicate names, links, absolute paths and path traversal. The existing common restore verifier may be used only with a task-owned destination. Never restore into or repair the peer cache namespace as part of this review.
3. Match the manifest, all seven source files, toolchain/configuration files and unchanged common checker to the exact source commit. Match the proof and manifest hashes to `source-review.md`. Record the original-action contract hash as well. If a hosted plan legitimately includes additional changed roots, require that all seven contribution roots are present and that every planned root passed; do not silently discard additional failures.
4. Require the exact action identifier and the exhaustive audit root in the plan. Require the unchanged local-S root `CompletedTrineFaceWMeasuredZeroRegularity` to be fresh alongside the five new implementation modules and `Audit`.
5. For standard hosted evidence, verify the recorded Lean identity and configuration against the commit, the incremental Lake build's success, and `strict-inherited.inputs_stable = true`. The standard build uses Lake's transitive dependency tracing before the fresh pass. Retain the producer and checkpoint provenance of cached inputs; the fresh proof outputs remain separately reviewable.
6. For adapter evidence, additionally require a qualification graph covering the full final contribution. Compare every project dependency's source bytes with the exact source commit; check qualified external source/output bytes and package pins; match actual imported artifact hashes to qualified original artifacts or successful task-local prerequisite receipts. Check missing or changed prerequisites and their downstream closure. Current cached graph metadata for a narrower draft is insufficient for this final check.

## Fresh compiler results

Require a completed success record for every planned root: status `passed`, exit code zero, `inputs_stable = true`, the expected compiler digest and the source hash in the frozen plan. For hosted builds the summary must be `strict-roots-passed-review-required` with exit code zero. For adapter builds `final_requested` and the supplied exact source commit must also agree.

Read the exact commands. Require `-DwarningAsError=true` with no later contrary option and verify that the worker gate is the unchanged repository gate. Check every per-root log hash and inspect actual diagnostics; failed, interrupted, blocked, warning-bearing or missing records cannot pass.

For each root require the actual six output companions, each matching its receipt and checkpoint hash:

- `.olean`
- `.olean.private`
- `.olean.server`
- `.ilean`
- `.ir`
- `.ir.sig`

The fresh namespace must exclude every planned root's inherited outputs. Check the original strict-output bytes, not an alias subsequently repointed to another run. Do not infer the existence or integrity of all companions merely from the driver's success status: the common strict driver records whatever output files exist but does not independently require this six-part inventory.

## Executed exhaustive audit

Parse the actual final `Audit` log, whose hash is bound to the successful strict receipt. Require unique declaration rows, one origin summary for each of the six implementation modules, and one final summary. Reject unknown or duplicate origins, duplicate declaration names, malformed or missing records, and any extra required-public head.

The expected required-public inventory is the exact 14-head list in the reviewed `Audit.lean`: 12 theorems and two definitions. Check each head's module, kind, nonprivate status and `required_public` flag against that inventory. The reused local-S theorem must belong to its own existing module; it must not be attributed to the new consumer.

For every origin, reconcile declaration, private and required-public counts against its declaration rows. Reconcile all origin totals against the final summary. Every recursive axiom array and the final distinct-axiom set must be contained in `{propext, Classical.choice, Quot.sound}`. The final set must equal the union of the actual per-declaration arrays. The source audit enumerates all constants by actual module origin from the nonexporting environment, including private and generated declarations; the actual transcript must demonstrate that this code executed successfully.

## Findings from the local adapter inspection

The inspected adapter correctly excludes every final plan root from the fresh JainFirst namespace, hashes all six known dependency companions during qualification, and invalidates selected cached descendants of a project source that changed. In the inspected narrow preparation, 1,344 project sources included 11 absent prerequisites; no selected cached module directly imported one of those absent prerequisites. This is a dated observation about that preparation, not a guarantee about a later expanded graph.

The following limitations require the checks above:

- The inspected preparation covered only `OrdinaryCore`; the final graph must cover the entire contribution.
- The adapter's `--final` branch binds plan roots to the source commit, but does not itself bind every project dependency, manifest or configuration file to that commit.
- `_strict_check_seeded` records direct artifact input stability, commands, logs and outputs. Its success status alone does not validate the six-part inventory, zero-warning transcript, or exhaustive audit transcript totals.
- The adapter creates top-level external namespace aliases into a peer's dependency directory. Its fallback alias-creation branch could write through such a directory alias if an external companion alias is absent. External namespaces must be inspected without creation, replacement, unlinking or repair. The root was notified of this hazard before final use. The independent receiver itself needs no writes to any dependency view.
- The adapter's SQLite catalog retains entries across changed catalog snapshots unless explicitly cleared. Final provenance should therefore be checked against the actual supplied inventories/receipts, rather than treating mere presence in that database as current provenance.

## Result to record after actual review

Publish a separate result identifying the exact source SHA, run and attempt, artifact/checkpoint hash, reviewed file hashes, every root's outcome, the actual audit counts and axioms, and any remaining failures. Preserve successful prerequisite progress even when the action cannot be accepted.

Only after these actual checks and the source review both pass may the action be considered for **Conditional** acceptance on the unchanged coherent-correction-family predecessor. This procedure never proves that predecessor, uniform right-inverse bounds, correction existence or smoothness at the longitudinal endpoints of the compactified square. No blueprint status is changed by this document.
