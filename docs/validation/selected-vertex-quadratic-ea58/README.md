# The numerator at a vertex of the fixed graph

[Source f572077d4](https://github.com/gexahedron/unit-vector-flows-lean/commit/f572077d465e3c44ca5d8ae25bb56fafe02d3f03) in [PR #524](https://github.com/gexahedron/unit-vector-flows-lean/pull/524) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/61532232af52ca0cb4c3167055d1447d716b90b9/blueprint/index.html#vertex-zero--invariant-quadratic) `vertex-zero--invariant-quadratic`.

## The evaluation

The vertex values are the three units given by the generic circulation on the original edges, in the order specified by the incidence equivalence. The vertex sum gives z = x + y in characteristic two. The unit type supplies all three nonvanishing conditions.

Use the same two triples of binary coefficients for every argument of the diagonal. The [order comparison](../../../JainFirst/Unconditional/FirstTorusOrder/Selected.lean) gives equality of the original diagonal with the two permuted evaluations on this one circulation. Applying the common formula to both sides gives the two hypotheses of [invariant_quadratic](../../../JainFirst/Pairwise/VertexInvariantQuadratic.lean). Neither equality is assumed at arbitrary values of the variables.

The conclusion leaves two possible values of xyz times the actual distinguished diagonal. The dual number calculation resolves this alternative separately.

## Verification

Native run `1797212227554591000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedVertexQuadratic/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 6 declarations, including 0 private ones, and checks 3 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49192932632, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49192932632/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 61532232af52ca0cb4c3167055d1447d716b90b9 \
  --contribution ci/lean/contributions/selected-vertex-quadratic-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
