# No directed cycle in the selected torus error

[Source 21a07ebae](https://github.com/gexahedron/unit-vector-flows-lean/commit/21a07ebae95bff3089ff06650df0e21f8c6fe528) in [PR #515](https://github.com/gexahedron/unit-vector-flows-lean/pull/515) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/11106df75cfd30bd2856b43061472d2fff222ea4/blueprint/index.html#vertex-zero--nilpotent) `vertex-zero--nilpotent`.

## The matrices

Fix an incidence order and take the ordinary torus before inserting the first edge. Row 2 in [the compact comparison](../../../JainFirst/Unconditional/CompactBasedHomotopies/Paper.lean) supplies finite sets of isolated autonomous orbits and positive-neck relative strips of state index minus one. The two matrices here are exactly the ones in that row. The same proof applies to each of the finitely many changed orders, without identifying their different ordinary generators.

The hypothesis `SmallCurvature` is the allowance in [the simultaneous selection theorem](../../../JainFirst/Validation/OriginalCompactIndexedPrimaryThenRelative.lean) for the initial stage with the two small endpoint Hamiltonians. It uses the two selected parameters `bu'` and `bu` and the relative choice `c.2.2` at every finite neck. The original weights and all three selected regular families are unchanged.

## Excluding cycles

For a nonzero entry of the ordinary differential, the chord units factor out of the sum over the complete orbit fibre. The split count is therefore nonzero. Its selected local crossing has an isolated representative of energy π. A nonzero entry of the other matrix gives a genuine relative strip of state index minus one. The strict curvature allowance makes the sum of their corrected areas positive in either order.

A directed cycle would give a nonempty closed word. The full chord paths match exactly between neighbors. Each term has the area of its signed square plus the difference of the same cap function at its two chords. These differences telescope. Comparison with the stationary strip gives zero total area because the state indices sum to zero. This contradicts strict positivity. The proof uses no common neck length among the different relative levels.

The conclusion concerns the directed support. Bijectivity of a comparison and the interaction of two incidence orders enter the next action.

## Verification

Native run `1797208362308749000` checked 8 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedTorusError/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 343 declarations, including 320 private ones, and checks 17 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49185765262, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49185765262/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 11106df75cfd30bd2856b43061472d2fff222ea4 \
  --contribution ci/lean/contributions/selected-torus-error-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
