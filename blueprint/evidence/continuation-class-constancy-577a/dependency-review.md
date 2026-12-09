# Prospective dependency correction and bounded layout review

## Review outcome and scope

The proposed dependency correction is mathematically justified for
`transverse-test-image--continuation-class-local-constancy`: replace the broad
`capped-weights--continuation-moving-track-labels` input by the actually used,
already Formalized `continuation-regularity` input. The original statement and
assumptions remain verbatim. This is a plan and independent source/layout review,
not an action-status change or compiler-evidence acceptance.

Reviewed repository source: `647d8755a4e4811a06c4ddab0114c98cdc3bf9b8`.
Reviewer: independent `cache_setup` agent, session `577a734b336d`,
9 December 2026. No milestone, frozen structure, frozen layout, lock, area
classification, or generated page was edited during this review.

There is one concrete layout constraint: the proposed source and target currently
occupy the same row of the same panel. Consequently **the edge replacement cannot
preserve every node position and also pass the unchanged renderer's ordering
guard**. A minimal change in the number of affected nodes moves only the target,
then reroutes only its five incident edge groups. The bounded candidate below
preserves all other 790 node groups and all other 2,327 edge groups exactly.
No global layout generation is needed or proposed.

Final status promotion remains contingent on accepted fresh compilation,
exhaustive axiom review, independent original-contract review, and independently
verified real hosted artifacts. The synthetic exporter fixtures are not proof
or acceptance evidence.

## Concrete layout refinement after the initial review

The initial geometry proposed below has been superseded by the separately
prepared and reviewed candidate saved in `layout/`. Its centre is
`(7570.00, -3862.07)`, delta `(+53.30, +227.11)`, on the existing sewing-weight
and rigid-compactness row. It has 26.57 pt and 34.41 pt horizontal gaps to its
neighbors. The final candidate reduces preserved edge underpasses from the
initial proposal's eight to three, matching the original location's count.

The unchanged renderer/order/input checks and full DAG/final-ancestor checks
pass on isolated copies. Exactly the same one node and five incident edges
change; every other node, edge and layout subtree remains identical. The new
routes avoid every nonincident node with 2 pt padding. Root inspected the
rendered local crop independently. See `layout/report.json`,
`layout/exact-changes.json` and `layout/candidate.patch` for exact evidence and
`layout/README.md` for guarded re-preparation against a fresh checkout.
No actual blueprint change or proof-status promotion is made by this plan.

## Unchanged mathematical contract

Original statement:

> For every required continuation problem and every pair of full chords x, y,
> the original labelled class of native K-strips is locally constant on the
> index-one fibre of K from x to y with its native topology.

Original assumptions:

> Use the required selected comparison problems and retained data specified in
> continuation-analysis--end-window-passage.

The prospective `needs` array is exactly:

```json
[
  "continuation-analysis--native-local-zeros",
  "signed-classes",
  "native-labelled-square",
  "continuation-regularity"
]
```

Only the final entry changes. No node is added, removed, renamed, regrouped, or
split. The active edge count remains 2,332, and the active node count remains 791.
The broader moving-label action keeps its own status, statement, assumptions,
consumers, and other incident edges.

## Why the replacement follows the proof

The broad moving-label action quantifies over retained fixed comparison `K`
solutions, relative-homotopy `H_tau` solutions, and their limit profiles. Its
inputs include `continuation-analysis--parameter-data`, the later relative-family
construction. The present local-constancy action concerns the fixed selected
comparison problems.

The proof uses the fixed-`K` inclusion directly:

- `ContinuationMovingCoefficientLabels/Geometry.lean` proves
  `selectedTrack_subset_movingCoefficientLower` from the actual physical track
  and the literal coefficient-cylinder assembly. The proof of this inclusion
  does not take a relative-family construction as a hypothesis.
- `ContinuationMovingCoefficientLabels/NativeView.lean` provides
  `movingStripCoefficientView` and the installed-class readback while retaining
  the same compactified physical map, complete chord paths, and analytic track.
- `ContinuationNativeClassLocalConstancy/RegularWitnessMoving.lean` applies that
  inclusion to the same retained native regularity witness and the installed
  `retainedK_coefficientClass` in both comparison directions.
- `ContinuationClassLocalConstancy/Main.lean` consumes `PaperFamilyRegular` at
  the caller's existing parameter and weight across the existing nine required
  paper problems. The independent `Consumer.lean` uses the accepted original
  regular-parameter selector and carries that one output parameter through the
  class-constancy conclusion.

Importing a module that also defines relative-family constructions does not make
those additional constructions hypotheses of this theorem. The accepted artifact
review must still audit the actual declarations and their axioms; this source
review does not replace that check. The stronger relative-family action is not
being promoted by deleting its unnecessary direct arrow into this fixed-`K`
action.

The independent mathematical review for this contribution is
`mathematical-review.md` in this directory. The proposed edge correction records
the actual used regularity prerequisite and does not change the mathematical
claim to fit the available proof.

## Exact reachability check

The following checks were performed on copies of the current in-memory graph;
the repository graph was not changed. Closure counts below include their root.

| Graph | Closure of the final `target` node | Closure of the local-constancy action |
| --- | ---: | ---: |
| Current graph | 791 | 167 |
| Requested one-edge replacement | 791 | 165 |

The final theorem's before/after ancestor sets are identical: no lost or added
node. The local action loses precisely these two unnecessary ancestors:

```text
capped-weights--continuation-moving-track-labels
continuation-analysis--parameter-data
```

There are no added local ancestors because regularity was previously reached
through the overly broad parent. The existing shortest prerequisite chain is:

```text
local-constancy
  needs capped-weights--continuation-moving-track-labels
  needs continuation-analysis--parameter-data
  needs continuation-regularity
```

Deleting the broad parent without adding the direct regularity edge is **not**
an adequate alternative: regularity would no longer be reachable from this local
action. That deletion alone also loses
`continuation-analysis--universal-onto`, in addition to the three nodes in the
chain after local constancy. The proposed replacement preserves regularity and
its universal-onto prerequisites.

The added edge cannot introduce a directed cycle: its source is already an
ancestor of the target in the current DAG. The final implementation should still
run the normal full DAG and selected-witness validation.

## Why a completely unchanged layout cannot work

Both nodes belong to area `edge`, panel `edge-continuation`:

| Frozen node | Center x | Center y | Horizontal radius | Vertical radius |
| --- | ---: | ---: | ---: | ---: |
| `continuation-regularity` | 8428.69 | -4089.18 | 113.55 | 27.32 |
| Local-constancy action | 7516.70 | -4089.18 | 115.68 | 27.32 |

`blueprint/build.py::fixed_graph` checks, for every edge whose endpoints are in
the same panel, that the source's actual shape-center y is strictly less than the
target's. Here the two numbers are equal. Updating an edge path, its group
transform, its opacity, or its title cannot satisfy that invariant. The guard
must remain unchanged, and the panel classification must not be changed merely
to avoid it.

`build.py --freeze` regenerates the whole organized layout.
`build.py --relayout` also regenerates it and explicitly rejects a simultaneous
mathematical-structure change. Neither command is suitable for the requested
bounded correction.

## Initial candidate one-node adjustment (superseded)

Move only the local-constancy action to:

```text
center = (7629.44, -3980.93)
radii  = (115.68, 27.32), unchanged
translation of its shape/text coordinates = (+112.74, +108.25)
```

This uses the next existing row in its current panel. The node fits between
`transverse-test-image--continuation-weight` on the left and
`continuation-analysis--endpoint-compactness` on the right, with a horizontal
bounding-box gap of 13.34 points on each side. Its candidate bounding rectangle
has no overlap with any other current ellipse-node bounding rectangle. The
separate final-theorem box is outside this panel. At implementation time, repeat
the collision check against all current shapes because other agents may have
changed the snapshot.

The new source-to-target order is `-4089.18 < -3980.93`. Its other same-panel
incoming edge still starts above it at `-4186.83`, and its only outgoing edge
still ends below it at `-3732.61`. The panel, area, root viewport, background
geometry, and all other node coordinates can remain unchanged.

This is minimal in the number of nodes requiring a geometry change: at least
one endpoint must move to satisfy the strict ordering check, and only the target
moves. It is not a claim that the numerical displacement minimizes a geometric
optimization objective. It is a concrete, legible placement on an existing row.

The node group retains its ID, link, text, dimensions, and classification. Update
its actual ellipse and text coordinates; merely adding a group transform would
leave `fixed_graph` reading the old center and would not solve the invariant.

## Exactly affected edge groups

The current target has four incoming edges and one outgoing edge. Only these
five groups may acquire new path/arrow geometry:

| Existing group ID | Relationship after the proposed correction |
| --- | --- |
| `edge1198` | `continuation-analysis--native-local-zeros` to local constancy |
| `edge1199` | `signed-classes` to local constancy |
| `edge1200` | `native-labelled-square` to local constancy |
| `edge1201` | Replace the old broad moving-label source by `continuation-regularity` |
| `edge1203` | Local constancy to `transverse-test-image--continuation-boundary-count` |

`edge1201` must be keyed by its old title when locating it, then acquire the new
source/target title and ordinary within-panel styling. Its ID can remain stable.
All other existing edge IDs, titles, path data, arrow polygons, transforms,
opacity, order, and attributes must be preserved exactly.

For bounded rerouting, construct a temporary Graphviz input with all node centers
and dimensions pinned to the frozen values, except for the one proposed target
position. Request only these five edges from `neato -n2`, with
`notranslate=true` and fixed node sizes. Before using the result, check the
reported centers against the requested coordinates. Import only the five edge
groups, never the temporary graph root, background, node groups, dimensions, or
any unrelated edge. Normalize their coordinates consistently with the existing
outer SVG transform; do not retain an extra temporary-graph translation.

Alternatively, directly route these five paths from the verified frozen shape
boundaries. Either method needs a visual check of this small panel and the two
long incoming edges. If a new route would require changing an unrelated route,
revise the five routes instead. No global rerouting or panel packing is part of
this plan.

## Surgical publication procedure after acceptance

1. Re-read the current main branch and repeat the source-contract, ancestry,
   exact incident-edge, and coordinate checks. Preserve concurrent contributions.
   First save an untouched snapshot and hashes of the files listed below.
2. In `blueprint/milestones.json`, change only the target's specified `needs`
   entry for this structural correction. Keep `statement` and `assumptions`
   byte-for-byte identical. Any later evidence/status fields must be separately
   justified by the real accepted contribution.
3. Apply the identical one-entry change to that node in `blueprint/frozen.json`.
   Keep all other mathematical structural records identical.
4. In `blueprint/frozen_layout.json`, modify only the target's geometric
   coordinates and the five groups above. Preserve every other subtree exactly;
   leave `layout_areas.json` and the SVG root/panel/area geometry unchanged.
5. Update the scoped target record in the existing source-audit receipt,
   `blueprint/evidence/complete-source-audit.json`: use
   `build.py::reviewed_action_digest` on the actual reviewed record, record the
   exact dependency rationale and real accepted proof sources, and add their
   source hashes. Preserve all unrelated `activeContracts` records. A digest
   update is a record of completed review, not a substitute for review.
6. Record this explicit structural correction and the unavoidable one-node
   adjustment in `blueprint/frozen.lock.json`. Recompute the legitimate hashes
   of `frozen.json` and `frozen_layout.json`; keep the unchanged
   `layout_areas.json` digest and the counts 791/2,332. Do not remove any lock or
   disable any validation check.
7. Run ordinary `python3 blueprint/build.py`, without `--freeze` or `--relayout`,
   to rebuild the actual `blueprint/index.html`. Its normal structure, layout,
   top-to-bottom, source-review, selected-witness, final-proof-reachability, and
   DAG checks must all pass.
8. Independently compare the result with the snapshot: exactly one dependency
   replacement, one moved node, five rerouted incident edges, no other node/edge
   geometry changes, unchanged area inventory and root viewport, identical
   final-theorem ancestor set, and verbatim original statement/assumptions.
   Review the generated panel visually before publication.

The sparse checkout currently omits some existing build inputs, including the
source-audit receipt from its working tree. Read-only inspection used the exact
tracked blob. Before the future actual rebuild, materialize required inputs from
the then-current reviewed commit; do not fabricate replacement metadata.

## Reviewed layout/source fingerprints

These identify the inspected snapshot and are not permanent instructions to
replace a newer main-branch file.

| File | SHA-256 |
| --- | --- |
| `blueprint/milestones.json` | `af1c49b6e5f5899969bcef360f3e9f3dd769e5767bd21131392e290818c55c54` |
| `blueprint/frozen.json` | `53bfa9567c3bfe0383e8323aa491d464864d7f550afc7c91ea78769826300353` |
| `blueprint/frozen_layout.json` | `e0dae2d481e35db7698250b4875108c6b65df0abf3a89707e9839e56c8a86a3f` |
| `blueprint/frozen.lock.json` | `98bebeac1730fc18c3e61781c8fc029aa0367a4d1c087dbc9bb15643b71c41c5` |
| `blueprint/layout_areas.json` | `3335c4f8db7bdbb01fd60f3d2630a7a0b3ffa872005ee337baac9c58ca12b43a` |
| `blueprint/build.py` | `fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3` |
