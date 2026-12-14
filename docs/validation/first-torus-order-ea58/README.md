# Changing one incidence order at the first torus

[Source 61532232a](https://github.com/gexahedron/unit-vector-flows-lean/commit/61532232af52ca0cb4c3167055d1447d716b90b9) in [PR #522](https://github.com/gexahedron/unit-vector-flows-lean/pull/522) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/21a07ebae95bff3089ff06650df0e21f8c6fe528/blueprint/index.html#vertex-zero--incidence-order) `vertex-zero--incidence-order`.

## Common data

The finite index type is `Option (V × Bool)`. The original order is indexed by `none`. Every other index changes one vertex by exactly one of the two adjacent transpositions. The selected local family member and its isolated fibres, the admissible weight, the first edge, the end family and its parameter, and the assignment of units to edges are shared throughout. The auxiliary Hamiltonian has the chord bound from [the nearby height calculation](../../../JainFirst/Pairwise/TorusChordBound.lean).

The input `Prepared` gives the regular ordinary and end data for each order, the cylindrical windows and a selected regular stage parameter. It also bounds the two initial Hamiltonians. The theorem `simultaneous` supplies a positive bound that works for all the indicated orders. At those endpoints `select_trips` constructs the six compact continuation families and selects the six primary and three relative data. The choice uses the same weight for both directions and keeps the strict curvature allowance on the torus row. The implication applies to every such choice of regular endpoints. Global selection of endpoints is used when proving intersection.

## Why the scalar is independent of the order

The vertex projections differ by permutations of the three spheres. On the relative group a permutation transports each of the three degrees to its corresponding coordinate. Evaluating at the same physical dart removes the permutation. In particular the two characters on the fixed auxiliary carrier are equal before counting.

The square on each ordinary carrier is its own sum of local diagonals times the identity. Normalizing the chord units preserves that formula. The based homotopy on row 2, the support calculation and the bound on the auxiliary chord cardinality make the map to the common end bijective. The chain equation transports the scalar square. The end space is nonzero, so its scalar is unique. The sums agree and all other vertices have identical contributions. Cancelling them proves the two required equalities at the remaining vertex.

## Verification

Native run `1797211472399802000` checked 13 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/FirstTorusOrder/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 307 declarations, including 232 private ones, and checks 46 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49191534717, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49191534717/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 21a07ebae95bff3089ff06650df0e21f8c6fe528 \
  --contribution ci/lean/contributions/first-torus-order-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
