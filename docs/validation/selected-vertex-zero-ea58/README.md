# The full local matrix on the chosen height

[Source b5e648dce](https://github.com/gexahedron/unit-vector-flows-lean/commit/b5e648dce5c71b774c8a5cc9ddd6b42d7cd7be25) in [PR #530](https://github.com/gexahedron/unit-vector-flows-lean/pull/530) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/4098cbbaba3596938ed00b358f854c4a6c37450f/blueprint/index.html#vertex-zero) `vertex-zero`.

## The matrix and its square

Keep the selected local height and enumerate each complete isolated fibre. The matrix uses the inverses of the three units at the specified vertex. The scalar square calculation uses the parity and the antipodal symmetry of this member. It identifies every diagonal in the square with the [entry already proved zero](../../../JainFirst/Unconditional/SelectedVertexDiagonal/Diagonal.lean) and gives zero off the diagonal.

## Cancellation

The vertex automorphism fixes the first unit and exchanges the other two. It commutes with inversion on the group of units. This verifies the automorphism hypothesis of [the four-chord cancellation](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean) with the actual coefficients of this matrix. Applying it to the computed square gives zero on every entry of the original matrix.

## Verification

Native run `1797213449319575000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedVertexZero/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 7 declarations, including 5 private ones, and checks 2 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49195173918, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49195173918/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 4098cbbaba3596938ed00b358f854c4a6c37450f \
  --contribution ci/lean/contributions/selected-vertex-zero-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
