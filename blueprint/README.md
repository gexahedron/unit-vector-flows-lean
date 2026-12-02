# Jain’s first conjecture

The blueprint follows the pairwise proof through 316 milestones and 631 dependency arrows. Click a node to open its statement, Lean sources and mathematical references. [Interactive blueprint](index.html) · [SVG](dependency_graph.svg) · [Paper](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf).

Input and output caps, cap spaces, Fredholmness and neck identifications have individual nodes. Compactness, gluing and the cylindrical edge comparison are likewise broken down by construction. The earlier torus-generation argument has a separate diagram. [Torus-generation blueprint](torus_generation.html).

## Build and preview

From the repository root, run

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

Open `http://127.0.0.1:8765/blueprint/index.html`. Green marks a formalized statement, blue partial progress, white an open step and purple a conditional implication.

Edit `milestones.json` for proof status and Lean evidence. Edit `math-references.json` for citations. The build checks the dependency graph, source paths, manuscript fingerprints and reading locations. To check local copies of the cited external editions, use `python3 blueprint/build.py --reference-dir /path/to/reference-pdfs`.

The node IDs, prerequisites and layout are locked in `frozen.json`, `frozen_layout.json` and `frozen.lock.json`. An authorized structural change can be recorded with `python3 blueprint/build.py --freeze 'reason for the change'`. This step requires Graphviz.
