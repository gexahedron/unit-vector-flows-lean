# The vertex and edge constraints intersect

[Source 9da057115](https://github.com/gexahedron/unit-vector-flows-lean/commit/9da0571157ee46e2bf60a5486a7a352e1fb94797) in [PR #538](https://github.com/gexahedron/unit-vector-flows-lean/pull/538) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/5e3266a35ad50ded957ed3d5e0be556cda49d3c2/blueprint/index.html#graph-intersection) `graph-intersection`.

## Statement and choices

Theorem 6.4 concerns finite loopless bridgeless cubic graphs. For an empty edge type the unique assignment gives a unit flow, so the two constraints meet. Otherwise fix an edge and choose the incidence orders by cubicity.

The incidence comparison gives a positive bound on both Hamiltonians. Take a small positive split height for all orders and, for each edge, choose a nearby height with the full chord bound. The regular end choice is shared by the orders of this edge. The finite minima in the proof are taken **before** choosing the local trine data. They include the requirements for ordinary regularity, regular cylindrical members, signed incoming ends and the bound on the weight.

The [six-term selection](../../../JainFirst/Unconditional/RetainedPairSquare/Paper.lean) supplies a single local family and parameter below this common bound. Its four-chord matrix is the one used in the two transposition equalities. The comparison for one fixed edge suffices for invariance. The original order and its chosen ordinary member stay fixed as the proof then uses every edge.

## Terminal contradiction

The vanishing vertex diagonals give the zero split operator. Failure of the kernel inclusion at the initial stage propagates to a [terminal witness](../../../JainFirst/Unconditional/SelectedTerminalWitness/Paper.lean). This is an actual vector in the kernel of the full operator outside its image.

If the graph constraints were disjoint, the prescribed terminal Hamiltonian of this member would be zero. The [full chord type would be empty](../../../JainFirst/Unconditional/OrdinaryStage/ChordFiniteness.lean). Its vector space has only one element, so applying the terminal operator to zero gives the supposed witness. This contradiction proves the intersection. No count family, polynomial, regularity condition or comparison identity is a hypothesis of `graph_intersection`.

## Independent transcript comparison

The incremental run `1797220076674774000` on the combined prerequisites and the fresh run `1797221102983164000` agree on all 24 required signatures and all 151 declaration records. The review rechecked the 119,597 inherited file digests. The proof of the intersection quantifies over the graph and its graph hypotheses alone.

## Verification

Native run `1797221102983164000` checked 10 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedGraphIntersection/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 151 declarations, including 108 private ones, and checks 24 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49209791495, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49209791495/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 5e3266a35ad50ded957ed3d5e0be556cda49d3c2 \
  --contribution ci/lean/contributions/selected-graph-intersection-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
