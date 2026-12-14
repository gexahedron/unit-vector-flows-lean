# The selected ordinary base operator vanishes

[Source 5cfcd1455](https://github.com/gexahedron/unit-vector-flows-lean/commit/5cfcd1455ef0f713033916f5e28c521968e94525) in [PR #533](https://github.com/gexahedron/unit-vector-flows-lean/pull/533) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/b5e648dce5c71b774c8a5cc9ddd6b42d7cd7be25/blueprint/index.html#base-operator-zero) `base-operator-zero`.

## The ordinary operator

Take the generic circulation at the original incidence order. The empty-stage Hamiltonian is the sum of the vertex Hamiltonians. Its complex structure splits in those very coordinates. These are the two geometric inputs of the [graph product calculation](../../../JainFirst/Pairwise/GraphNativeFiniteCount.lean).

Every local endpoint occurs in the enumeration by pairs of booleans. For any two endpoints, evaluate the corresponding entry of the [proved zero matrix](../../../JainFirst/Unconditional/SelectedVertexZero/Matrix.lean). This yields the required vanishing sum over the full local fibre, with the same inverse incident coefficients. The product calculation gives zero on the whole base matrix. Uniqueness of the finite enumeration data identifies the result with the raw count for any given enumeration.

## Verification

Native run `1797213848788135000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedBaseZero/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 14 declarations, including 13 private ones, and checks 1 required public signature. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49195920641, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49195920641/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base b5e648dce5c71b774c8a5cc9ddd6b42d7cd7be25 \
  --contribution ci/lean/contributions/selected-base-zero-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
