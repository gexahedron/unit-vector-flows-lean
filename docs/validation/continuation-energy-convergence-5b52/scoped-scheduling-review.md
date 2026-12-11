# Scoped check scheduling review

This checkpoint changes one scheduling field in
`.github/workflows/continuation-energy-convergence-check-5b52.yml`.

The cancellation condition is true only for pull request **195**, head branch
`codex/continuation-energy-convergence-20261209-5b52`, and the same source repository.
The unique `continuation-energy-convergence-check-5b52` group is retained.

## Concrete reason

The obsolete `4b3e1078` run `48441928869` began checkout on 2026-12-10 at
01:01:14 UTC while the repaired `c87f79c0` candidate waited behind it. That old
revision contains the thirteen source errors already captured by the completed
`cb8` run, whose entire log, failure identities and cache progress are preserved.
No accepted proof result depends on the obsolete run.

The newer reviewed revision can now supersede an obsolete check in this
contribution's own group. Global runner admission is separate and is not
guaranteed to become immediate.

## Exact reviewed difference

- Previous workflow SHA256: `a590e0d8e5aa44e1ac970cd39f88bb0b9d0d064d60d9a88a6275a5ae09926d29`.
- New workflow Git blob: `d32f3128b6517d47851dd99d3b34c18d137a5fba`.
- New workflow SHA256: `cd570f9fec19165e96a3a8331153f888be4765c174b60773dc3f47a89c8aea63`.

Only the `cancel-in-progress` line changes from false to the exact conditional
expression. The source branch, pull-request trigger, unique group, read-only
permissions, compiler/dependencies, cache verification, infrastructure tests,
twenty implementation roots plus Audit, strict fresh checking, memory limit,
axiom review, evidence and cache publication steps are unchanged.

The root integrator, independent coordination reviewer and build/evidence watcher
reviewed the scope and current provider semantics. The coordination reviewer
independently reconstructed the one-line change from the exact prior workflow and
matched its entire published candidate byte for byte.

Official provider documentation:
https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency

## Acceptance boundary

A cancelled run is not successful evidence. It is not assumed to finish its
artifact/cache steps. The eventual evidence receiver must bind a completed,
successful exact run, attempt and proof head, with the new workflow hash among
its thirty exact source/control pins. The normal fresh checks and independent
mathematical acceptance remain required.

All twenty implementation files and the owned Audit/manifest/helper are unchanged
from `c87f79c0a9ea6bda3884892bb69356e6af61fca4`. The blueprint remains Open.
