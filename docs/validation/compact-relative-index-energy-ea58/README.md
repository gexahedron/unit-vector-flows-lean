# Energy at fixed state index over every compact neck

[Source aaef6b693](https://github.com/gexahedron/unit-vector-flows-lean/commit/aaef6b693a8ce1aa4cf39dcfee699605ee0c0645) in [PR #451](https://github.com/gexahedron/unit-vector-flows-lean/pull/451) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/1692001f2f59f08735f7a33625ff152bb23e1928/blueprint/index.html#compact-comparisons--parameter-fixed-index-energy) `compact-comparisons--parameter-fixed-index-energy`.

## Application to v2

The [graph theorem](../../../JainFirst/Unconditional/CompactRelativeEnergy/Paper.lean) uses the [three based trips](../../compact-bases-20261213.md) in order. The first is based at auxiliary end 2, the second at auxiliary end 0, and the third at the ordinary stage before insertion. It takes the six directed members with their fixed parameters, the original weight and the one regular triple in the prescribed ball. The coordinate projections all have norm at most the given radius. The conclusion places each bound after the choice of full chords and index, before the choice of neck length or solution.

The [native estimate](../../../JainFirst/Unconditional/CompactRelativeEnergy/Energy.lean) reads the state derivative after both parameters are frozen. Every native solution has a measured index by the supplied regularity, including the zero-length case. The definition also accepts measurements at the centre of an original Fredholm section. It does not impose an index formula as a condition on the solutions being bounded.

For two such strips with the same integer index and full endpoint paths, apply the [compact matched-index formula](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndex.lean) with one term in the string. The second strip can have a different neck length. The difference has Maslov number zero, so the [area calibration](../../../JainFirst/Unconditional/FixedContinuationEnergy/Pair.lean) gives zero signed area.

The [area calculation for varying equations](../../../JainFirst/Unconditional/CompactRelativeEnergy/Difference.lean) evaluates the two reparametrizations separately. Each uses its own original equation and its own end threshold. The two endpoint Hamiltonians agree, so the corrected energies agree. The [curvature bound](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactCorrectionBound.lean) bounds the correction uniformly over the prescribed ball. The common-value argument also covers an empty index fibre. No convergence of solution classes, compactness of the moduli space or gluing result enters this estimate.

## Verification

Native run `1797152172876532000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactRelativeEnergy/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 92 declarations, including 61 private ones, and checks 8 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49089835502, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49089835502/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 1692001f2f59f08735f7a33625ff152bb23e1928 \
  --contribution ci/lean/contributions/compact-relative-index-energy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
