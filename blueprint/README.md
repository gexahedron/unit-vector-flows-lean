# Frozen proof blueprint

The simplified proof of Jain's first conjecture has **221 milestones and 426 arrows**.
The diagram opens locally. Drag to pan, scroll or use +/− to zoom, and use Fit
to see the whole graph. Click a node for its statement, prerequisites, status,
reading locations and Lean sources. Older bookmarks have aliases for the
corresponding steps in the revision. [Interactive diagram](index.html) ·
[Standalone SVG](dependency_graph.svg) · [Simplified manuscript](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[Remaining formalization plan](../leftover_plan.md).

In §3 the finite-coefficient torus count gives split-generation. Each graph
brane is a retract of a finite torus twist. A nonzero idempotent survives the
successive Laurent quotients. A rank-one morphism between the two images at
the residue field detects a total morphism between the graph branes.

In §§4–5 the fixed product structure gives zero trine curvature. The two
class-labelled unary counts vanish. Three forward-cap identities give three
cycles, and the unknown last column determines which even cycle and functional
to use. Tensoring these local pairs gives the vertex product class.

Green indicates a formalized statement in its stated scope, blue indicates
partial work, white an open construction, and purple a conditional implication.
The unconditional graph theorem is open. Each popup gives the mathematical
source and edition, section or theorem, page and a phrase to find. Literature
links lead to public sources. Project-specific adaptations identify the
geometric construction still needed.

## Frozen structure

`frozen.json` fixes node IDs, titles, groups and prerequisites.
`frozen_layout.json` stores node positions, labels, arrows and vector shapes.
`frozen.lock.json` records their hashes and the request authorizing the revision.
A normal build verifies the lock and regenerates the SVG and its embedded copy
in the HTML with current evidence and status colours. To record progress, edit
`milestones.json` and the corresponding reading locations in `math-references.json`.
Helper lemmas can be recorded in the existing milestone details.

## Rebuild and preview

From the repository root, with Python 3.9 or newer, run

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

Open `http://127.0.0.1:8765/blueprint/index.html`. A normal build uses the
published files and the stored layout. It checks Lean source paths, graph
acyclicity, citation coverage, public source URLs, manuscript labels, page
ranges and PDF/TeX fingerprints. Run Lean separately to verify the theorems.

## Reference catalogue

`math-references.json` gives the reading locations for every milestone. Its
page numbers and SHA-256 fingerprints identify the editions used. To verify a
separately supplied collection of external PDFs against those fingerprints, run

```sh
python3 blueprint/build.py --reference-dir /path/to/reference-pdfs
```

The included v2 manuscript is checked on every build. When a source edition
changes, check the reading locations before updating its fingerprints.

A structural revision requires an explicit request. Record it with
`python3 blueprint/build.py --freeze 'the authorizing request'`. Refreezing
regenerates the lock and layout and requires Graphviz.
