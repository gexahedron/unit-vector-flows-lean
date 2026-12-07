# Independent source review of the compact-escape metadata integrator

Reviewer: `/root/frontier_review`, independently of the helper author. **PASS for the final reviewed script**, subject to its mandatory artifact and independent-acceptance inputs actually passing. This review does not accept a compiler artifact or execute metadata integration.

Reviewed helper: `/workspace/scratch/ecb52ac89d85/build/integrate_escape_metadata.py`.

SHA256: `3a74f83b6156322bcdd3dad4ffd527bee38e40f9166f469b4d29f94dd6fc0c8e`.

## Corrections verified

1. The root reviewer identified the initial omission of the matching `blueprint/atomic/catalogue.json` record. The ordinary blueprint builder requires every active record to equal that catalogue record exactly. The final script checks initial target equality, modifies only the same target's `files` and `evidence` in both places, checks proposed equality, preserves every other catalogue record and every non-node catalogue section, and includes the catalogue in its clean-tree guard, planned writes and scoped rollback.
2. I identified that the initial clean-tree guard omitted the generated pages. A pre-existing uncommitted `index.html` or `dependency_graph.svg` edit could therefore have been overwritten by rebuilding. The final script includes every `GENERATED` path in that guard. No such uncommitted edit was present in the inspected checkout.

## Latest-main and concurrency preservation

The integrator requires a full explicitly supplied main SHA, exact equality with the fetched `origin/main`, and that main be an ancestor of the current integration HEAD. It reads the current metadata rather than reconstructing it from the original proof checkpoint.

I independently inspected latest main `c19e12d93b53dffe69e6854558fa73826a90805c` and the merged integration HEAD `81b1b1c3ba03318290d8bcda731ed33bbb68c2c0`. Quadradot's `gluing-smoothness--stage-twisted-equation-continuity` is `proved` in both the current active graph and catalogue. The current counts are 505 proved, 100 open and 3 conditional. The script derives its displayed counts from that current graph and validates the existing audit totals; it does not restore the older counts.

All non-target action records and non-target action audit records are compared before/after for exact data equality. The target's statement, assumptions, prerequisites, title, group, paper binding and status are pinned by the reviewed contract hash and are preserved. The target remains `open`. The same existing source-review digest must be current before supporting checks are appended. Coordination changes replace only the single owned compact-escape claim paragraph; all other claim paragraphs are compared for equality. The README replacement is restricted to its one current count paragraph; historical paragraphs are retained.

Before writing, the script rechecks HEAD, all captured scoped files and every accepted project source. Existing differing durable evidence is rejected rather than overwritten. New continuity sources are outside this compact-escape evidence and are not changed.

## Artifact, source and review gates

The script requires the frozen verifier's provider-authenticated success result for proof commit `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6`, verifier SHA `3f7ca85687d801e528504f1c20b6ef11f3fe45f36299aefac06537660d1819da`, five owned roots, thirty owned output parts, four audit origins and thirteen required theorem heads. It checks the archive digest and a separate independent acceptance record binding the exact artifact review, archive, run, proof commit, verifier and independent report bytes. This intentionally consumes those completed reviews; it does not substitute a new unreviewed verifier execution.

The accepted manifest binds the current closure and before/after source/configuration snapshots. The snapshots must agree. The current integration tree must match **every imported project source** from that closure plus `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`; it is not merely a check of the five root files. The five roots additionally match their frozen digests and actual blobs at the immutable proof commit. Coverage is checked against the accepted project-receipt count. The source checks are repeated before writing and after rebuilding.

Thus latest-main changes to an imported source cause a failure and require new evidence; unrelated additive work is preserved and does not invalidate this exact compact-escape closure.

## Frozen presentation and history

The script invokes only the ordinary `blueprint/build.py`, with no freeze or relayout option. Frozen layout/lock/area files and build/template inputs are byte-checked unchanged. The actual live page is rebuilt. Both historical generated pages are required to remain byte-identical. The current builder itself checks frozen structure/layout, historical manifest preservation, active/catalogue equality and current source-audit bindings. Header content is retained through the unchanged page template. The integrator never fetches, commits, pushes, merges or edits Lean sources.

## Validation boundary

Read-only source inspection, independent current-tree/main comparisons, and Python AST parsing passed. I did **not** call the integration program, including its dry-run acceptance path, and did not rebuild the blueprint. No artifact is accepted by this review. No remaining concrete source defect was identified in the final helper.
