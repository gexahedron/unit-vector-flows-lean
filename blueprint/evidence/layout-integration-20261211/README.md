# Integrate the added proof actions into their related panels

The owner reported that the newly added nodes were too far away. The appended reconciliation area and tree lanes preserved old coordinates but separated prerequisites from their related proof development. This explicitly requested visual revision replaces that placement.

All 39 added actions are now inside the existing minimal-disc, relative homotopy analysis, composition, end-breaking and comparison panels. The detached area is removed. All 688 mathematical records, 1,739 dependencies and statuses are byte-identical to PR323. The guarded `build.py --relayout` and explicit `--refresh-tree-layout` regenerate the grouped and complete tree views without changing the mathematical structure.

The grouped view is 22.9% narrower and uses 15.4% less area. Prerequisites remain above results inside every panel, every arrow exits below and enters above, and all routes retain the shared quadratic geometry and separate opposing lanes. Both independent geometry audits have zero issues. The independent panel/render review is in independent-review.md.

Saved numeric viewport links now include the frozen-layout fingerprint. After an explicit relayout, obsolete or legacy coordinates fall back to Fit. Ordinary status/evidence updates keep the same layout key and preserve the camera. One regression test covers the screenshot’s old viewport and both matching/mismatched layout versions; all 42 tests pass. No browser-runtime inspection is claimed.

The actual index.html and dependency-tree.html are rebuilt. The paper, mathematical statuses, Lean sources, pinned Lean controllers, cache and workflows are unchanged. PR323’s old position-preservation verification remains a historical record of that mathematical reconciliation; this separate visual revision intentionally updates positions at the owner’s request.
