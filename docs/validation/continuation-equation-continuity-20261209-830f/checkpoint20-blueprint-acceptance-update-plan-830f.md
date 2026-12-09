# Conditional blueprint acceptance update plan

**No acceptance or blueprint change has been made.** This plan reads integration `ac93213c5b7d26f5fe93824ce5fd8b7458d60406` and the frozen proof head `ce64be11f681e2d7f4a14d503af8c8fc723df174`. Apply it only after successful original-packet verification, fresh/Audit and actual closed-type/original-action review, and successful checked-integration-to-prospective-merge reconciliation.

## What the current schema requires

Our node is exactly the original action and remains Open. All four prerequisites are Formalized. C19 has 791 nodes and 2,340 arrows, with 606 proved, 178 open and 7 conditional. The existing `reviewed_action_digest` is `2c2e07a111ae10e5e4fd70f30343c7a09a07ea1110b92e4ed7f4fe17996b7d22`.

The builder hashes the entire node except generated `sources`, `mathReferences`, `mathContext` and `mathReferenceNote`. It checks every active contract, every cited/source-check path, and every entry of the global `sourceSha256` map. A status change therefore requires a new digest bound to the final node. This source-drift validation does not establish mathematical acceptance.

## Exact permitted update

| File/record | Conditional update |
| --- | --- |
| Our node in `blueprint/milestones.json` | Change `status` from `open` to `proved`; preserve the two current context files and append the 57 exact owned implementation/audit files; replace the obsolete Open evidence with the accepted theorem, same-family scope and exact evidence references. |
| Our `activeContracts` entry | Preserve the earlier review basis and context checks; append `continuationEquationContinuity830f` and the final-source checks listed in the JSON; compute `nodeSha256` using the unchanged builder function after all node fields are final. |
| New `continuationEquationContinuity830f` record | Record exact proof head, checked C/base and prospective M, original run/attempt/job/artifact and bytes, original action/current contract, verifier and mathematical reviews, actual fresh and exhaustive audit totals, source identities and downstream limitations. |
| Global hash maps | Append only our new source/evidence/review entries. Preserve every existing path/hash pair. A conflicting existing hash requires reconciliation, never an automatic refresh. |
| `statusCounts` | Recompute from the entire latest merged node list. On C19 alone the result would be 607/177/7; never hardcode these counts for later main. |
| Generated outputs | Run ordinary `python3 blueprint/build.py` after acceptance. Publish the actual `blueprint/index.html` and normal generated diffs. |

Preserve the original statement, assumptions, title, group, paper label, dependencies, all other node fields and all metadata. Preserve every peer contract and evidence record, historical audit/check/date fields, and all prior hashes. No node or arrow is added or removed. The four direct consumers remain Open; the normal builder may update their ready-input borders automatically.

## Source checks to add

The JSON binds current declaration locations for the final paper producer, `PaperContinuousFrames`, the exact retained projection and its continuity theorem, `PaperRetainedIsContinuous`, both compact/moving predicates, `HasLocalGaugeNativeC1`, `UniformStateC1OnClosedBall`, the base identity gauge, full-fibre naturality and the original six-field continuous source-gauge structure. Confirm these locations and closed types against the accepted source. The stronger predicate retains actual background and original offset continuity along with the same positive source ball. No equality with an older selector, correction theorem or infinite-neck assertion should enter the evidence prose.

A suitable unique acceptance path is `blueprint/evidence/continuation-equation-continuity-830f/acceptance.json`. Its concrete hashes and successful run fields must come from the accepted packet. Avoid circular hashes through the complete-source-audit file or generated HTML.

## Validation and concurrency

1. Start from the root-owned latest-main snapshot. Assert our action is still unchanged, all prerequisites are proved, and the intended node has not been edited by a peer. Preserve exact baseline node/audit/layout/header identities.
2. Compare the prepared update with that baseline: only our allowed fields, append-only owned evidence/hash records and recomputed global status counts may change. Use `build.reviewed_action_digest` directly; compact JSON separators would produce a different digest.
3. Run the unchanged ordinary builder, without `--freeze` or `--relayout`. Its assertions check active contracts, all source hashes, DAG, preserved routes, mathematical references and frozen structure/layout. Independently check the newly linked acceptance/review bytes; the builder does not process strict proof receipts.
4. Verify frozen files, layout areas, template and mathematical references remain byte-identical. Verify the generated SVG retains positions, geometry and viewport, with only expected status styling, border and tooltip changes. The main header remains title, status legend, area navigation and zoom/fit controls, with no operational or archive prose.
5. Verify the actual index payload matches the reviewed final node and counts. Check normal archived/bundled outputs preserve their historical records. Recheck latest main before the final compare-and-swap/merge; if it moved, reconcile and rerun the necessary checks instead of replacing peer data.

Accepted nearby-coordinate and disc-equation-continuity records demonstrate the current append-only evidence pattern. They are schema examples; their proof acceptance does not transfer to our action. Some frozen file bodies were unavailable in the partial clone, so this preflight binds their immutable Git identities and the lock's recorded hashes only. The final normal build must verify their actual bytes. No build, test, source edit, ref update or status promotion was run for this plan.
