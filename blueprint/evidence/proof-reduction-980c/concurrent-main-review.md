# Current-main integration audit, 11 December 2026

Independent read-only review by `integration_audit`.

**Decision: reapply the existing eight-retirement migration to current main, retaining both peer node records verbatim.** The mathematical retirement specification remains applicable. Its baseline and count fields, integration report and generated projections must be refreshed; publishing the old generated files directly would overwrite accepted peer progress.

## Exact ancestry and attribution

- Reviewed local parent: `296399ffdbcb2ce08c22402f3445d361d966273c`.
- Reviewed current main: `567539c1d72b10e93004a23382ee1da85a505e61`.
- `git merge-base HEAD origin/main` is exactly the reviewed local parent, so this is an ordinary additive integration, not a rewritten or divergent main.
- Only three first-parent commits followed the local parent: component attachments (`5ceb6c91`), equation continuity (`7d600e1e`), and phase normalization (`567539c1`). The very long ordinary log incorporates old side-branch histories in this shallow checkout.
- The two new finite-weighted-boundary Lean files, their merged evidence, the paper source and its PDF have not changed between these parents.

| State | Nodes | Proved | Open | Conditional | Unfinished |
|---|---:|---:|---:|---:|---:|
| Original local parent | 678 | 606 | 71 | 1 | 72 |
| Current main | 678 | 607 | 69 | 2 | 71 |
| Current main after these eight retirements | 670 | 607 | 62 | 1 | 63 |

The peers removed one unfinished action through a proof acceptance and moved another Open action to Conditional. This contribution independently removes eight unfinished actions (seven Open and one Conditional). The aggregate improvement from the original parent is nine unfinished actions, but this contribution must claim only eight.

## Peer changes that must be retained

Only two complete active node records changed, with no additions or deletions and no change to the graph's prerequisite edges or top-level metadata:

1. `continuation-maps--breaking-equation-continuity`: Open → proved; files and acceptance evidence updated.
2. `continuation-maps--breaking-phase-normalization`: Open → Conditional; statement, assumptions, full `conditionalOn`, files and evidence updated. The statement correctly says phase zero holds eventually, and both original same-family premises must remain verbatim. This is the one Conditional action that remains after the proposed migration.

All eight proposed retirement node records are byte-equivalent as parsed JSON between the two parents. All of their direct supplier records are likewise unchanged. The two changed peer records may occur transitively in retained cones; the existing migration's universal surviving-contract and ancestor-set assertions preserve them rather than retiring or promoting them.

## Source and projection parity

All 15 source-check paths named by the seven consumer entries in `spec.json` are byte-identical between the two parents. All named Lean source paths in the six pinned mathematical reviews remain unchanged. The validator and router files checked by `migrate.py` are byte-identical. No new Lean compilation is required merely to reconcile these unchanged supporting sources.

The current-main changes overlap these locally modified tracked files:

- `blueprint/milestones.json`
- `blueprint/atomic/catalogue.json`
- `blueprint/evidence/complete-source-audit.json`
- `blueprint/dependency_graph.svg`
- `blueprint/index.html`
- `blueprint/layout-audit.json`

Frozen node/panel/area geometry, frozen locks, math references, atomic manifest and atomic decisions have not changed. Rebuilding projections from current-main inputs with the original unmodified builder preserves peer statuses and source-acceptance records.

## Safe integration procedure

Checkpoint the completed local change before modifying it. Refresh the migration inputs from `567539c1d72b10e93004a23382ee1da85a505e61`, set `spec.baseline` to that commit, change `baselineCounts` to 678/607/69/2 and `targetCounts` to 670/607/62/1, and rerun the existing migration. Preserve the original pinned mathematical reviews as historical reviews of the unchanged target/supplier contracts; record this fresh integration review separately. Preserve the two new peer records and their complete-source-audit records exactly. Rebuild and rerun the manuscript reference reindex using the existing completed paper. Review final surviving contracts, ancestor closures, counts and geometry against the new parent.

The original 72 → 64 result remains valid as a historical local result, but the publication should present **71 → 63 unfinished at its actual parent**. The current blueprint should display **62 Open, 1 Conditional and 607 proved**.
