# Jain’s first conjecture

The revision-37 blueprint contains exactly 227 prerequisites of the full-proof node and 484 dependency arrows. Click a node for its mathematical statement, source files, status and references. [Interactive blueprint](index.html) · [SVG](dependency_graph.svg) · [Paper](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf).

The proof fixes round complex structures at both time boundaries throughout the compact-stage strip and continuation arguments. Actual finite round disc fibres are handled by rotations and explicit hemispheres. Revision 37 transports the complete isolated strip carrier by homeomorphisms of the translation quotient, uses direct ordinary height-tail estimates, proves confined height-strip rigidity by finite energy and local exactness, and takes the trace coefficient exponent directly from its normalized geometric half-Maslov character.

Four former prerequisites are now archived: separate weighted operator conjugacy for the vertex symmetries; the independent trace area-exponent route; compact-family interpolation coercivity; and the balanced-to-height interpolation gap. Ordinary quotient-chart coverage, intrinsic parity, actual continuation estimates, compactification/gluing and universal coefficient gauges remain active. Removing an unused route does not prove its former obligations.

The latest GitHub main closes the actual incoming hemisphere Maslov evaluations and the full-trace monotonicity identity. The remaining trace-character work concerns its geometric sphere-end restrictions and outgoing Hamiltonian transport. The fixed round minimal-disc development uses normalized affine representatives, polynomial right-solutions, the actual completion map and a bounded marked source slice; its nonlinear chart and quotient attachments remain explicit.

The [archive](archived.html) contains 212 auxiliary or superseded milestones. These records are outside the active proof graph and retain their statements, evidence and pruning reasons. Existing bookmarks redirect to them. The earlier [torus-generation diagram](torus_generation.html) is also available.

## Build and preview

From the repository root, run:

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

Open `http://127.0.0.1:8765/blueprint/index.html`. Green marks a formalized statement, blue partial progress, white an open step and purple a conditional implication. Counts of these statuses are not estimates of the amount of mathematical work completed.

Edit `milestones.json` for proof status and Lean evidence. Edit `math-references.json` for citations. The build checks source paths, manuscript fingerprints and reading locations. To check local copies of the cited external editions, use `python3 blueprint/build.py --reference-dir /path/to/reference-pdfs`.

The node IDs, titles, prerequisites and layout are locked in `frozen.json`, `frozen_layout.json` and `frozen.lock.json`. An authorized structural change can be recorded with `python3 blueprint/build.py --freeze 'reason for the change'`. This step requires Graphviz.

## Preservation and scope

The original 400-node snapshot and its reference index remain unchanged. The current 439-record catalogue is partitioned into 227 active and 212 archived records. [Decisions](pruning/decisions.json) and the [manifest](pruning/manifest.json) record the exact GitHub base, delivery provenance and reason for every retained or archived node.

Every build validates the exact target prerequisite closure, the active/archive partition, preservation of all original records, source paths, manuscript fingerprints, reference locations, the dependency DAG and the layout lock. Dependencies describe mathematical necessity rather than every internal Lean import. Superseded delivered trace implementations are replaced by the current upstream geometric construction, with the required period and coefficient conclusions supplied by its half-Maslov companion.
