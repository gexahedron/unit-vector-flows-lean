# Independent post-migration graph, contract and geometry review

**Verdict: PASS.** The active graph and the actual rebuilt HTML exhibit a net reduction of eight unfinished actions, from 72 to 64, without adding actions, promoting surviving statuses, weakening surviving contracts, losing surviving prerequisites or moving the frozen nodes/panels/areas.

Reviewer: `blueprint_audit`, 11 December 2026. Exact integration parent: `296399ffdbcb2ce08c22402f3445d361d966273c`. This is a separate post-migration review; the six earlier pinned reviews were not edited. The checks below were recomputed independently from `git show` of that parent and the current artifact bytes, rather than accepting the migration report's conclusions.

## 1. Exact graph change

| Quantity | Parent | Current | Change |
| --- | ---: | ---: | ---: |
| Active actions | 678 | 670 | -8 |
| Formalized (`proved`) | 606 | 606 | 0 |
| Open | 71 | 64 | -7 |
| Conditional | 1 | 0 | -1 |
| Total unfinished | 72 | 64 | -8 |
| Direct prerequisite arrows | 1,654 | 1,620 | -34 |

There are zero added action IDs and zero status changes among the 670 survivors. Exactly these eight IDs are absent from the current active graph:

1. `collar-coverage--disc-raw-full-convergence` — formerly Conditional.
2. `collar-coverage--parameter-full-convergence` — formerly Open.
3. `ordinary-low-dimensional-compactification` — formerly Open.
4. `cylindrical-comparison--comparison-chain-maps` — formerly Open.
5. `transverse-test-image--independent-weighted-map` — formerly Open.
6. `continuation-homotopies` — formerly Open.
7. `continuation-homotopies--end-breaking-finite-energy` — formerly Open.
8. `continuation-homotopies--weighted-boundary` — formerly Open.

I independently traversed both graphs, rejecting missing dependencies and cycles. For EVERY surviving action v, the current full ancestor set is exactly the parent's full ancestor set minus these eight retired IDs. There are no other lost prerequisites and no newly introduced mathematical prerequisite. The final target's ancestor set shrinks from 677 to 669 and still contains every other active action. Thus transitive reductions of direct edges have not discarded unfinished producer work.

## 2. Surviving contracts and the full-class premise

For every survivor, all node fields other than `needs` and `evidence` are unchanged. In particular, this includes statement, assumptions, status, files, witness data, conditional premises, title and group, wherever present. Exactly seven surviving records have changes, confined to needs/evidence; no weaker statement has been substituted.

The canonical operator/witness bindings in the pre-existing metadata are unchanged. The only metadata keys changed by the migration are retired-ID bookmark aliases and the new `proofReduction980c` accounting entry.

The COMPLETE original conditional hypothesis of `collar-coverage--disc-raw-full-convergence` is present verbatim in the evidence for all three explicitly inheriting targets:

- `collar-coverage--disc-physical-jets`;
- `collar-coverage--disc-coverage`;
- `pair-square--local-height-curvature`.

This includes the separate explicit `hclass/classAddition` input on the original common class range, with the full signed boundary-labelled class, original face, side, node and mark. It retains the sentence that this class equality is consumed and is not deduced from physical jets or finite energy. The metadata also contains the three corresponding inherited-premise records. The class work has not disappeared with the Conditional node.

Original conditional-hypothesis UTF-8 SHA-256: `484ded8f2128affd4fe1088d99c4f8df6c14df5a7612ec3e16e410b77a21ab1e`.

## 3. Archive and evidence integrity

`blueprint/atomic/history/proof-reduction-980c-before.json` retains exactly the 15 original changed records: the eight retired actions and the seven surviving consumers whose needs/evidence changed. Each full record is JSON-equal to its exact parent record. The eight retired records also remain unchanged in the atomic catalogue; all 670 surviving catalogue records equal the active records.

The history's original metadata equals the parent's metadata, and its retired source-audit contracts equal the parent's contracts. The source audit's active inventory is exactly the 670 active IDs. All pre-existing source digests are preserved. All six earlier pinned review files still match the migration's recorded SHA-256 values.

I verified that the following eight implementation/validation files are byte-identical to the parent: `blueprint/build.py`, `blueprint/template.html`, `blueprint/organized_layout.py`, `blueprint/route_layout.py`, `blueprint/arrow_geometry.py`, `blueprint/geometry.py`, `tools/lean/ci.py` and `tools/lean/lean_gate.py`. This migration has not weakened a validator.

## 4. Frozen node, panel and area geometry

I compared recursive frozen-layout JSON objects directly with the parent, rather than comparing only bounding boxes:

- All 670 surviving node objects are exactly unchanged.
- All 34 panel objects are exactly unchanged.
- All seven area objects are exactly unchanged.
- After removing edges and the eight retired node objects, the complete remaining scene-object sequence is exactly unchanged, including its order.
- Root SVG attributes and the viewport are unchanged.
- `layout_areas.json` differs only by removing the eight retired IDs from their existing panel memberships; every remaining membership and all other classification data are unchanged.
- The frozen lock has exactly 670 nodes and 1,620 arrows, and all its file hashes match current bytes.

The arrows are rerouted for the changed prerequisite relation using the unchanged router. An independent invocation of the existing geometry validator on the frozen graph reports zero issues, zero crossing edges/pairs, zero own-node excursions, zero opposing straight/curve overlaps and zero opposing edge pairs. All 1,620 arrows exit at the bottom, enter at the top, and depart/arrive downward. The maximum endpoint/arrow gap is approximately 1.53e-12 points, numerical roundoff. All 25,556 curve joins are checked under the original `atlas-quadratic-v1` geometry.

## 5. Actual rebuilt HTML and SVG

This review inspected the actual current `blueprint/index.html` after the rebuild, not just metadata or a planned build.

I decoded its embedded `const data` JSON and checked:

- exactly 670 published action IDs, matching the active inventory;
- exactly 606 Formalized and 64 Open actions, with no Conditional action;
- every field from each active source node equals its published value;
- the published `source_digest` equals the SHA-256 of current `milestones.json`;
- every published source-file hash matches the corresponding actual file bytes;
- the displayed legend says Formalized (606) and Open (64), with no Conditional legend entry.

The HTML's embedded SVG is exactly the current `dependency_graph.svg` apart from the latter's final newline. Its actual node/edge inventories equal the 670 active nodes and 1,620 current prerequisite arrows, with no retired graph node or dangling edge. Its node/panel/area objects retain the frozen geometry exactly after ignoring only the documented dynamic status paint, tooltip and completion attributes. I ran the existing geometry validator independently on this actual published SVG as well; it returned the same zero-issue result described above.

These are artifact, payload and vector-geometry checks. This review does not claim a separate browser interaction test or a second paper typesetting run.

## 6. Reviewed artifact hashes

These hashes bind this review to the bytes inspected. A later HTML rebuild may change its generated timestamp; any material source/graph/layout change requires a new comparison.

| Artifact | SHA-256 |
| --- | --- |
| `blueprint/milestones.json` | `c5a152413f9bf1e1f33d236cfb846ccda3799ccdf6790c1686118941d7e32b06` |
| `blueprint/index.html` | `90a33e1c53c8c5a2e211e7ef37c42f94bc41ed085b4b1da4bf96ca72047e74b1` |
| `blueprint/dependency_graph.svg` | `787fe0afe1760dc1fcfcc63d6c28f1d11458053daaafbc4341f25dcb9c0177da` |
| `blueprint/frozen_layout.json` | `f76ee6bbf98fd9f3bf56de31d3ef1486c35f6334acf3087b69259969b30a7c0a` |
| `blueprint/layout_areas.json` | `625015cca513d1f290bdafa1339b1eaabcc555477ccf2b30569128c86fcb119d` |

The mathematical validity of the eight deductions is covered by the earlier pinned reviews. This post-migration review confirms that their accepted scope is faithfully reflected in the active graph, retained contracts, inherited class premise, archive and delivered blueprint.
