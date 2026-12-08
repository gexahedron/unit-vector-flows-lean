# Scoped infrastructure source review

Action: `cylindrical-continuation-energy--collared-maslov`.

Reviewed source commit: `fe6aaee8b57eed731598b9aee06018174c09e2b0`.

Review date: 8 December 2026. Reviewer: the `phase_design` agent of session `7ecd`, independently reviewing the scoped workflow and evidence exporter prepared by the root agent. After reporting two hardening opportunities, the reviewer implemented those changes with the root agent's authorization. This record distinguishes that source review from later verification of a real hosted evidence packet.

## Verdict and limits

**The scoped infrastructure passes source review. This is not a compiler verdict or mathematical acceptance.** The review found no bypass of the existing build gates and no promotion from cached dependency progress to proof acceptance. No Lean compiler, recursive-axiom audit, hosted run or downloaded compiler artifact was accepted by this review.

The Python syntax check for the exporter and the scoped `git diff --check` passed. These checks establish syntax and patch cleanliness only. They do not establish that the Lean contribution compiles, that a hosted check succeeds, or that the original geometric contract has been discharged.

## Exact roots and unchanged gates

The contribution manifest fixes these seven implementation roots under `JainFirst.Unconditional.ContinuationCollaredMaslov`:

- `NativeSections`
- `ClosedDifference`
- `GeometricMaslov`
- `CappedMaslov`
- `SelectedApplication`
- `SelectedRelativeApplication`
- `Consumer`

Its only audit root is `JainFirst.Unconditional.ContinuationCollaredMaslov.Audit`. The exporter hard-codes these names and rejects a different manifest root list, including a same-sized substitution. The build plan must contain exactly their sorted union and the same audit list.

The workflow calls the existing `tools/lean/ci.py` planner and `build --fresh`; neither that common builder nor `lean_gate.py` was changed by the scoped workflow/exporter contribution. Existing strict warnings, fresh owned namespaces, inherited-input inventories and exhaustive-audit compilation remain in force. The scoped workflow is restricted to PR 123 from the same repository and the exact contribution branch.

## Source, run and receipt binding

Before planning, the workflow checks that `HEAD` is the expected two-parent PR integration commit, that its second parent is the event's PR head, and that the event base is an ancestor of its actual first parent. That first parent is the checked base. The exporter requires both plan base fields to equal it in hosted execution.

Packaging checks the plan's source hashes against the current owned source, requires the plan's source commit to be the checked `HEAD`, and compares the build summary's complete plan and compiler/configuration identity with the current values. The evidence manifest records repository, run ID, attempt, workflow SHA, event name, checked SHA, PR head, event base and checked base. The artifact name also contains the run ID and attempt.

A packet whose build status is `strict-roots-passed-review-required` must contain exactly eight successful, stable strict receipts. The inherited-input inventory must report stable inputs for the exact owned roots. Each receipt's source hash, compiler hash and module-log hash is rechecked against the packaged source, checked compiler identity and packaged log. All six exact output companions must be present and match their receipt hashes: `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` and `.ir.sig`.

Every included file has a SHA256 and byte count in the manifest; the archive has a separate SHA256. The exporter rejects symlinks, unexpected run files, changed packet inputs and oversized packets. Inherited dependency inventories are included, while the borrowed dependency files themselves are excluded.

## Failure evidence and cache ordering

The workflow runs packaging after a build failure when a build step ran. The packet preserves the builder's recorded status rather than replacing failure with success. If an early failure or hard termination leaves no valid run summary, packaging fails; that absence is not evidence of a passed check. Successful packaging of a failure record does not repair the earlier failed build step.

Small logs, receipts, source hashes and fresh owned outputs are uploaded before the separate incremental cache save. The manifest records the restored cache key, planned cache key and ABI key. Cached dependency progress is explicitly separated from owned compiler evidence and mathematical acceptance. The packet's acceptance field continues to require independent axiom and original-contract review.

## Exact reviewed bytes

The following SHA256 values are those at the reviewed source commit above. Any later change to one of these files requires review of that change before reusing this verdict.

| File | SHA256 |
| --- | --- |
| `.github/workflows/collared-maslov-check-7ecd.yml` | `fc349c1788562b25b77fcd88a9232b27e0099ef650d90df48ca11a456b1315c6` |
| `tools/lean/collared_maslov_evidence_7ecd.py` | `359ede1632a498c151c481a23a93c9d5b9ae255898da79e74c9b409fe423b5a3` |
| `ci/lean/contributions/collared-maslov-20261208-7ecd.json` | `11ff6e59b57e1b5bebb6fd93a7e28ed6d08f5aaff95d6b9c5cfc00b9f7d0181e` |
