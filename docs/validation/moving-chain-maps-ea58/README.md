# Both moving comparison counts are chain maps

[Source 93a61a7c1](https://github.com/gexahedron/unit-vector-flows-lean/commit/93a61a7c1e4deea94b00fcc13dd0d19f2ee531db) in [PR #500](https://github.com/gexahedron/unit-vector-flows-lean/pull/500) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddfbca0fcbcb396a2746ba7cdae6c6559f052786/blueprint/index.html#cylindrical-comparison--comparison-chain-maps) `cylindrical-comparison--comparison-chain-maps`.

## Application to the proof

[The native identity](../../../JainFirst/Unconditional/MovingChainMaps/Direct.lean) fixes the two moving members and their selected endpoint profiles. Each operator counts the original finite weighted index-zero fibres. The correspondence between an outgoing path in one direction and an incoming path in the other is a relabelling of that entire path. The profile selection, the index and the coefficient are preserved.

[The final specialization](../../../JainFirst/Unconditional/MovingChainMaps/Paper.lean) takes the same regular stage and moving parameters as the comparison proof. It uses the actual incoming sum equivalence and the outgoing full-chord equivalence. The incoming operator is triangular with its cross count. The outgoing operator is the one given by the native block identification. The conclusion is the pair of identities
`D₁ (inclusion x) = inclusion (D₀ x)` and
`D₀ (projection y) = projection (D₁ y)`.
They hold on all vectors in these coordinates.

## From the fixed equations to the two identities

1. Compare the signed area and the index of the source with the ordered retained levels. Matching cancels all intermediate paths. The index difference is even. Energy bounds and nonnegative measured indices leave just one unit of index and exhaust the energy. A level of index zero away from the centre is stationary.
2. After removing stationary levels, either the compactified square converges or a single nonstationary strip breaks off at an end of an index-zero continuation. The two levels keep the entire intermediate chord. Smooth readings and the energy sum use the same subsequence.
3. At each such breaking the inverse on the physical slice, residual decay and coverage supply a continuous tail. The measured class of its correction has index one. Sewing along the full path multiplies its coefficient. Two labels meeting arbitrarily late give the same broken pair, including its translation class.
4. [The cut](../../../JainFirst/Unconditional/MovingChainMaps/Cut.lean) uses local constancy and the locally real native index-one fibre. The finite end sum at each pair of paths vanishes. [The algebra](../../../JainFirst/Unconditional/MovingChainMaps/Algebra.lean) expands its two summands as the two orders of the differential and the continuation map. Characteristic two equates them.

No differential-square condition or chain-map hypothesis is used. The homotopy is a separate statement.

## Verification

Native run `1797197250728428000` checked 42 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingChainMaps/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 6910 declarations, including 6103 private ones, and checks 84 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49166176775, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49166176775/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base ddfbca0fcbcb396a2746ba7cdae6c6559f052786 \
  --contribution ci/lean/contributions/moving-chain-maps-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
