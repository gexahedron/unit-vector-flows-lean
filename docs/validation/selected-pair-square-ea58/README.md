# Six degrees on the selected four-chord matrix

[Source 4e9f2c5eb](https://github.com/gexahedron/unit-vector-flows-lean/commit/4e9f2c5eb36448c1040c2acde901038c3cf25ce3) in [PR #537](https://github.com/gexahedron/unit-vector-flows-lean/pull/537) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/6d19fa95469d07ac1e93f4f2390320505006dc87/blueprint/index.html#pair-square--degree-support) `pair-square--degree-support`.

## The selected data

The [six-degree argument](../pair-square-support-ea58/README.md) takes a geometric description of the ends as input. For use in the graph theorem we must get it on the **same height family and parameter** that supply the four-chord matrix. The bound imposed by the graph comes first.

Fix the height amplitude and a positive upper bound for the weight. The [end construction](../../../JainFirst/Validation/OriginalTrinePairSquareEnds.lean) gives a second positive bound. We apply the original selector below their minimum, retaining the relative energy-index law, the index system, the original finite fibres, the rate and the positive weight. We use its output both for the ends and for the matrix.

## From the ends to the Laurent polynomial

At the prescribed chord indexed by `(false, false)` take the ends from the retained input. The compactness argument keeps the full middle chord. The disc alternative records the signed integral native class of the original source. Therefore the [support proof](../../../JainFirst/Pairwise/PairSquareSupport.lean) can cut a nonminimal degree at the ordinary broken ends alone. No count or collar at a disc enters the argument.

The four-chord equivalence reindexes the sum over every middle chord. The two factors are the original matrix entries with inverse units and row indexed by output. The resulting two triples of binary coefficients are quantified before the field and the three units. The same formula consequently applies to every order of the three incident values at a vertex. The theorem permits any finite enumeration of the isolated fibres.

## Verification

Native run `1797220032773212000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RetainedPairSquare/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 7 declarations, including 0 private ones, and checks 4 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49207768183, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49207768183/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 6d19fa95469d07ac1e93f4f2390320505006dc87 \
  --contribution ci/lean/contributions/selected-pair-square-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
