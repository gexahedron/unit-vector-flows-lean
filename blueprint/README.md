# Jain’s first conjecture

The revision 34 blueprint shows the current proof through 270 milestones and 591 dependency arrows. Every displayed milestone lies in the prerequisite closure of the graph theorem. Click a node to open its statement, Lean sources and mathematical references. [Interactive blueprint](index.html) · [SVG](dependency_graph.svg) · [Paper](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf).

The [searchable archive](archived.html) preserves 153 auxiliary or superseded milestones, including the historical smooth-surgery-trace identification, winding and dual-number counts, selected vertex parameter paths and all-arity polygon machinery. Each record includes its original statement, status, sources and a reason for leaving the current diagram. Existing bookmarks redirect to the archived record. The earlier [torus-generation diagram](torus_generation.html) is also available.

All existing Lean theorem modules are preserved. Revisions 33–34 add 27 files, imported through the pairwise aggregate. The current diagram retains genuine OPEN ordinary-index, simultaneous-symmetry regularity, native-count, coefficient-gauge, compactification/gluing and weighted edge-comparison obligations. Pruning does not prove those statements.

## Build and preview

From the repository root, run:

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

Open `http://127.0.0.1:8765/blueprint/index.html`. Green marks a formalized statement, blue partial progress, white an open step and purple a conditional implication.

Edit `milestones.json` for proof status and Lean evidence. Edit `math-references.json` for citations. The build checks the dependency graph, source paths, manuscript fingerprints and reading locations. To check local copies of the cited external editions, use `python3 blueprint/build.py --reference-dir /path/to/reference-pdfs`.

The node IDs, prerequisites and layout are locked in `frozen.json`, `frozen_layout.json` and `frozen.lock.json`. An authorized structural change can be recorded with `python3 blueprint/build.py --freeze 'reason for the change'`. This step requires Graphviz.

## Preservation checks

[Pruning decisions](pruning/decisions.json) record the action and rationale for every milestone. [The preservation manifest](pruning/manifest.json) fingerprints the original 400-node snapshot and records revision 34 provenance. The merged catalogue contains the 416 delivered milestones and seven explicit OPEN attachments. Its 423 records are partitioned exactly between the current diagram and archive. The build checks that no original milestone is lost, archived statements and evidence are retained, and the current diagram contains exactly the graph theorem's prerequisites.

`pruning/catalogue-math-references.json` preserves the full reference index; the current index binds exactly the active nodes. The revised 56-page manuscript, its 146 reading phrases/anchors and its isolated margin references were checked against the delivered revision. The new Lean modules, revision audits and combined pairwise import passed strict checks.
