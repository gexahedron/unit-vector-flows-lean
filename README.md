# Jain’s first conjecture on unit vector flows

Every finite bridgeless graph admits an S²-flow. For any orientation of its edges, one can put a unit vector in ℝ³ on each edge so that the incoming and outgoing sums agree at every vertex.

This source release contains the [statement for review](JainFirst/ComparatorChallenge.lean) and the [Lean proof](JainFirst/Unconditional/FinalTheorem/Main.lean) of `JainFirst.jainFirstConjecture`. The proof uses the 6,811 project modules in the import closure of the final theorem, including that module itself. Their contents, the toolchain, the Lake configuration, the dependency pins and the [Comparator configuration](comparator.json) are identical to the [development revision](https://github.com/gexahedron/unit-vector-flows-lean/blob/8d6ad53cf0b07b6a8b9f9c5be3e8a64e2575279e/README.md). That revision also preserves the [blueprint](https://github.com/gexahedron/unit-vector-flows-lean/blob/8d6ad53cf0b07b6a8b9f9c5be3e8a64e2575279e/blueprint/index.html), historical proofs and build evidence.

## Reading the statement

The [first conjecture in Open Problem Garden](https://www.openproblemgarden.org/op/unit_vector_flows) asks for a flow on the unit sphere in three-dimensional Euclidean space. The Challenge defines the graph and flow directly on top of two Mathlib imports. Compare its definitions with [Graph.lean](JainFirst/Graph.lean).

- Two finite types label the vertices and edges. Two functions give the tail and head of every edge. Parallel edges remain distinct. A loop appears on both sides of its vertex equation.
- A Boolean function on vertices specifies a cut. A single crossing edge would disconnect its endpoints if removed. Conversely, the component of an endpoint after removing a bridge gives a cut crossed only by that bridge. The cut predicate thus excludes precisely bridges, even in a disconnected graph.
- Reversing an edge and negating its vector preserves all equations. The formal quantification over orientations therefore gives the usual existence statement. Empty edge sets and isolated vertices require no special hypotheses.

The [background discussion](https://www.openproblemgarden.org/op/unit_vector_flows) explains how a seven-cycle four-cover gives an S⁶-flow in seven coordinates. The theorem here gives three coordinates. Jain’s separate antipodal labelling question is treated in [Graph Puzzles II.1](https://arxiv.org/abs/2603.23328). This submission makes no claim about a 5-flow.

## Reading the proof

The source is Theorem 1.1 of the [unfurled manuscript](https://github.com/gexahedron/unit-vector-flows-lean/blob/8d6ad53cf0b07b6a8b9f9c5be3e8a64e2575279e/paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf). [Cubic reduction](JainFirst/CubicReduction.lean) reduces the problem to a loopless bridgeless cubic graph. On the product of one sphere per half-edge, the three vectors at a vertex must sum to zero and the vectors at opposite ends of each edge must be negatives. The [equivalence](JainFirst/SphereIntersection.lean) turns a point satisfying both sets of constraints into a flow. The [intersection theorem](JainFirst/Unconditional/SelectedGraphIntersection/Paper.lean) supplies that point. It invokes the six-term calculation and the construction of the comparison maps used to impose the edge constraints successively. [Relabelling](JainFirst/GraphRelabel.lean) transports the result to arbitrary finite vertex and edge types.

Nikolay Ulyanov directed the project. AI systems generated the manuscript and formal proof. The [metadata](formalization.yaml) gives the sources, automation, roles and limits of review. The [earlier checks](https://github.com/gexahedron/unit-vector-flows-lean/blob/8d6ad53cf0b07b6a8b9f9c5be3e8a64e2575279e/comparator/README.md#verification-on-14-december-2026) include successful independent replays with con-leche and Nanoda. The earlier default Lean replay was interrupted. Palomar runs its own checks on this commit.

## Checking the release

Use the pinned Lean toolchain on Linux with bubblewrap available. The first build is large. From this checkout run

```sh
lake exe cache get
lake build JainFirst.Unconditional.FinalTheorem.Main
lake comparator
```

The Challenge contains the one deliberate proof hole and is compiled separately. The library entry point imports only the proved theorem and its dependencies. To inspect the result in Lean, use

```lean
import JainFirst.Unconditional.FinalTheorem.Main

#check JainFirst.jainFirstConjecture
#print axioms JainFirst.jainFirstConjecture
```

The [development audit](https://github.com/gexahedron/unit-vector-flows-lean/blob/8d6ad53cf0b07b6a8b9f9c5be3e8a64e2575279e/JainFirst/Unconditional/FinalTheorem/Audit.lean#L75-L90) writes both sums explicitly and checks the axiom list. The [preflight workflow](.github/workflows/palomar.yml) runs Palomar’s full verifier at a pinned revision.

[Apache License 2.0](LICENSE)
