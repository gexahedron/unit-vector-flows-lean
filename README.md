# Unit vector flows on bridgeless graphs

This repository contains a [Lean 4.36.0 proof](JainFirst/Unconditional/FinalTheorem/Main.lean) of **Jain’s first conjecture** on S²-flows.

> Give the edges of a finite bridgeless graph any orientation. One can assign a unit vector in ℝ³ to each edge so that, at every vertex, the sum of incoming vectors equals the sum of outgoing vectors.

Why exclude bridges? Sum the balance equations over the vertices on one side of a bridge. Every internal edge cancels, leaving the bridge vector alone. It would have to be zero. Jain’s conjecture says this is the only obstruction, even for graphs with loops, parallel edges or several connected components.

## Which proof to read

The formal proof follows **v2**. Version 1.5 uses weighted Floer cohomology of pairs. Version 1 goes through a more general intersection theorem and the Fukaya category.

| Manuscript | Blueprint | Formalization |
| --- | --- | --- |
| [v2 (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) | [Interactive](https://gexahedron.github.io/jain/#target) · [Offline](blueprint/index.html) | All 622 steps formalized · [Proof guide](docs/jain-current-20261212.md) |
| [v1.5 (PDF)](paper/v1_5_main/s2_flows_bridgeless_graphs_v1_5.pdf) | [Interactive](https://gexahedron.github.io/jain/index_v1_5.html) · [Offline](blueprint/index_v1_5.html) | [266 formalized, 255 open, 45 conditional](blueprint/README_v1_5.md) · [Ready to work on](https://gexahedron.github.io/jain/index_v1_5.html#status=inputs-formalized) |
| [v1 (PDF)](paper/v1_main/s2_flows_bridgeless_graphs.pdf) | [Interactive](https://gexahedron.github.io/jain/index_v1.html) · [Offline](blueprint/index_v1.html) | [208 formalized, 168 open, 32 conditional](blueprint/README_v1.md) · [Ready to work on](https://gexahedron.github.io/jain/index_v1.html#status=inputs-formalized) |

## How the proof works

First [reduce to a cubic graph](JainFirst/CubicReduction.lean). Put a unit vector at each end of each edge. At a vertex the three vectors must sum to zero, so each pair forms a 120° angle. Along an edge the two vectors must point in opposite directions.

The vertex and edge conditions define [two subsets of a product of spheres](JainFirst/SphereIntersection.lean). To [prove that they intersect](JainFirst/Unconditional/SelectedGraphIntersection/Paper.lean), introduce the edge conditions one at a time. Counts of pseudoholomorphic strips define a linear map at each stage. Its kernel always contains a vector outside its image. Disjointness would make the final vector space zero, a contradiction.

## Use the theorem

```lean
import JainFirst.Unconditional.FinalTheorem.Main

#check JainFirst.jainFirstConjecture
#print axioms JainFirst.jainFirstConjecture
```

[Graph.lean](JainFirst/Graph.lean) defines the graph, the cut condition and the unit flow. The [audit](JainFirst/Unconditional/FinalTheorem/Audit.lean) checks the statement with both sums written out. Lean reports only `propext`, `Classical.choice` and `Quot.sound`.

## Check the proof

Prepare an isolated checkout using the [build and cache guide](docs/build-cache.md). The first build is large. From the repository root, run the final theorem and its audit together.

```sh
python3 tools/lean/local_ci.py plan \
  --contribution ci/lean/contributions/jain-first-ea58.json \
  --output .lean-ci/jain-first.json
python3 tools/lean/local_ci.py build \
  --plan .lean-ci/jain-first.json --fresh --jobs 2 --memory-mib 5000
```

[Lean Comparator](comparator/README.md#verification-on-14-december-2026) checked the [standalone statement](comparator/Challenge.lean) and the proof’s axioms. We stopped its default kernel replay early. Con-leche and Nanoda independently accepted the exported proof.

[Build checks](docs/jain-validation-20261214.md) · [Sources, logs and replay instructions](docs/validation/jain-first-ea58/README.md)

---

The manuscript and formalization were written by AI. The paper credits AI-Slop as author and Nikolay Ulyanov as communicator. Independent review is welcome.

[Development history](HISTORY.md) · [Apache License 2.0](LICENSE)
