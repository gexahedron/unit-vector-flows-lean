# The terminal obstruction for the same ordinary family

[Source d0b944509](https://github.com/gexahedron/unit-vector-flows-lean/commit/d0b944509a6be64c5e9f9e7ad7cc9e5314a45e19) in [PR #531](https://github.com/gexahedron/unit-vector-flows-lean/pull/531) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/0642b5f3a4af248d1d40e42354eec746e61c0bfe/blueprint/index.html#terminal-kernel-witness) `terminal-kernel-witness`.

## Applying the comparison

Fix one ordinary family. For each edge, the end member and all cylindrical members are chosen at the same weight. Construct the moving family in each direction and select a regular primary parameter with the geometric index certificate. A single relative parameter works for the complete list of stages and endpoint pairs of this edge.

The signed incoming ends give the compactification at the very same cylindrical member. The six directed compact families and the three relative choices are supplied by [the selection proof](../../../JainFirst/Unconditional/FirstTorusOrder/Choose.lean). Substitution into [edge replacement](../../../JainFirst/Unconditional/SelectedEdgeReplacement/Paper.lean) gives the implication from the larger stage to the smaller one. The ordinary member and the incidence order stay fixed as the edge varies.

## Obtaining a vector

For the ordinary operator, exactness here means that every kernel vector belongs to the image. Induction on the finite set of inserted edges gives failure of that inclusion, starting from the previously proved failure at the empty stage.

The terminal conclusion includes an enumeration of all the chords and each complete isolated fibre. These exist by fixed-end compactness. With these enumerations the failure supplies a vector in the kernel and a proof that no vector maps to it. This excludes a vacuous failure caused by the absence of an enumeration.

## Verification

Native run `1797213494467915000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedTerminalWitness/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 37 declarations, including 32 private ones, and checks 5 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49195248165, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49195248165/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 0642b5f3a4af248d1d40e42354eec746e61c0bfe \
  --contribution ci/lean/contributions/selected-terminal-witness-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
