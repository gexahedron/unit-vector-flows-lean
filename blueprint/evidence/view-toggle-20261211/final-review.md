# Independent blueprint view-toggle review

**Verdict: pass for the requested static/source invariants.** The independent artifact harness completed **51 checks with zero failures** against the stable isolated checkout `/Users/n.ulyanov/.codex/worktrees/blueprint-compact-20261211-b3c/jain1`. This referee made no checkout edits and ran no blueprint build, layout generator, routing job or Lean command.

## Mathematical data and grouped layout

Both `index.html` and `dependency-tree.html` carry exactly the same complete enriched mathematical JSON. Every original node field is retained. Each view has precisely **633 distinct nodes and all 1558 distinct original dependency edges**, with **609 Formalized and 24 Open**; shared prerequisites have not been duplicated or reduced to a spanning tree. The baseline status and dependency maps agree exactly.

`milestones.json`, `math-references.json`, `layout_areas.json`, `frozen.json`, `frozen_layout.json`, `frozen.lock.json`, `arrow_geometry.py` and the complete published grouped `dependency_graph.svg` retain their baseline SHA256 values. Thus all grouped node, area, panel and arrow geometry is unchanged byte for byte. The grouped SVG still has seven areas and 34 panels, with viewBox `0 0 12991.09 8240.20`.

Grouped SVG SHA256: `08ba0f24a9abb0126124a3bc89c85573c18489ea6ad9c77e22f4eb68f6a67379`.

## Ungrouped geometry

The new SVG has zero `proof-area` or `proof-panel` groups and viewBox `0 0 23824.40 6014.12`. It uses the same `atlas-quadratic-v1` geometry. Both standalone SVGs equal the SVG embedded in their corresponding HTML page.

I independently reran the read-only geometry audit against both published SVGs and the full page data. Both reports have zero issues. In **each** view all 1558 arrows have bottom exits, top entries, downward initial tangents and downward terminal tangents. There are zero unrelated-node crossings, own-node excursions, opposing straight overlaps or opposing curve overlaps. The ungrouped audit applies prerequisite ordering to the entire DAG, including transitive prerequisites across former proof groups. All nodes and routes remain inside the viewBox. Maximum measured endpoint gaps are below `1.2e-12` SVG units.

Tree SVG SHA256: `deaba03d30c3bd192360f098f0c09dd5989b35e9841d8845478a9194358ac639`.

## Header, offline navigation and viewer

The default remains `index.html`. Both headers put the same two ordinary relative links, `index.html` and `dependency-tree.html`, inside the first-line controls before area navigation. Each page has exactly one correct `aria-current="page"`; both destinations exist offline. No external script or stylesheet was introduced. Both headers contain only the existing project title, status legend, view controls, zoom/Fit controls and empty area-navigation element; there is no revision, archive, producer or integration prose.

The tree contains no area/panel SVG groups. The unchanged script therefore creates no area buttons, and the existing `#area-nav:empty` rule hides the empty navigation. The shared controls retain keyboard focus styling.

After replacing only the embedded JSON with the original placeholder, **both complete viewer scripts equal the original baseline script exactly**, SHA256 `7d59f5cb87aad3dc9db91c3b66df279da8d5a179c428765e8555d84ef36c2370`. Node's syntax checker passes for both extracted scripts. Existing pan, zoom, Fit, details, deep links, keyboard controls, Canvas/SVG path consumption and hover behavior therefore use unchanged implementation. The actual-root user's original hover patch passes `git apply --check` against the final template; it was not applied or altered by this referee.

## Status painting and cache boundary

Both artifacts flag exactly the same **four** Open nodes whose inputs are all Formalized. The flags, stroke width and stroke color agree with the live mathematical statuses for every node, with no status promotion. Canvas adaptive border code is part of the unchanged shared viewer.

Source inspection confirms ordinary `fixed_graph` loads the separate locked saved layout for each view and uses the same live status/tooltip painting loop. It does not invoke Graphviz or the router. The tree lock has mode `ungrouped`, the correct node/edge census, and valid exact checksums for both full `frozen.json` structure and `dependency_tree_layout.json`. Explicit tree generation first rejects mathematical structural changes, and writes only the tree layout and lock. It does not replace grouped frozen geometry or `layout_areas.json`.

The added semantic test source also covers all shared prerequisite edges, global ordering, rejection of hidden frames/out-of-view nodes, cache reuse while generator/router calls are forbidden, ready-input repainting, stale dependency rejection and pre-generation structure rejection. I reviewed those tests without rerunning their fixture layout generation in this no-build/no-routing referee task.

A future mathematical refreeze changes the tree's structural binding and intentionally requires a subsequent explicit tree refresh. Ordinary status/evidence builds reuse both layouts; algorithm changes alone do not regenerate a frozen view.

## Verification boundary and receipts

No browser, browser fallback, local server or local-file-access workaround was used. This is a static/source/offline SVG audit; it does not claim an executed browser interaction, a rendered first-line appearance at every viewport width, or a browser performance measurement.

- `artifact-audit.json`: all 51 named checks and both artifact hashes.
- `grouped-independent-geometry.json` and `tree-independent-geometry.json`: complete independent geometry reports.
- `baseline.json` and `baseline-viewer.js`: captured baseline data/hashes and exact script.
- `audit_artifacts.py`: reproducible read-only harness; `--geometry` enables both full geometry reads.
- `design-audit.md`: scope and design requirements.

No blocking source or artifact issue was found within this verification boundary.
