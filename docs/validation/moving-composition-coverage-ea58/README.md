# Coverage of the moving composition ends at the original lengths

[Source 534e75e21](https://github.com/gexahedron/unit-vector-flows-lean/commit/534e75e21f49d9d1ad59329163f951bd8c6288bf) in [PR #453](https://github.com/gexahedron/unit-vector-flows-lean/pull/453) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/3702f08ef461076ac6c04a93035ea185c502d32e/blueprint/index.html#continuation-homotopies--composition-coverage) `continuation-homotopies--composition-coverage`.

## What is covered

[The application](../../../JainFirst/Unconditional/MovingCompositionCoverage/Application.lean) fixes the selected graph data, the proper stage, both ordered comparison members, the original weight, the two relative parameters in the one retained tuple and the frames. The index set of rigid pairs keeps the complete middle and outer chords. It chooses the correction for each pair before any approaching sequence or cutoff is supplied. The theorem covers either order, including at the empty stage. The coefficient character and caps play no role in this equality of actual maps.

For any of these [tails](../../../JainFirst/Unconditional/MovingCompositionCoverage/Branch.lean), the only convergence inputs are divergence of the neck length, smooth convergence in the two prescribed frames and convergence of energy to the sum. The conclusion holds eventually on the given sequence itself, at its actual lengths. It identifies maps on the full compactification. This is the composition part of [converse gluing in v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3154-L3191). Continuity of a parameterized collar and the comparison count are separate questions.

## Verification of the hypotheses

The inverse and centre estimate are those of the same selected equation. The [weighted Newton step](../../../JainFirst/Unconditional/MovingCompositionCoverage/Correction.lean) supplies a zero whose norm goes to zero. The [value estimate](../../../JainFirst/Unconditional/MovingCompositionCoverage/Value.lean) identifies any other zero with sufficiently small coordinate values. For this application the reverse trace implications come from the actual [lower](../../../JainFirst/Unconditional/MovingCompositionCoverage/Lower.lean) and [upper](../../../JainFirst/Unconditional/MovingCompositionCoverage/Upper.lean) frames. [Weighted membership](../../../JainFirst/Unconditional/MovingCompositionCoverage/Outer.lean) on the exterior regions is proved for the original maps by translating the fixed end rates. The [coordinate construction](../../../JainFirst/Unconditional/MovingCompositionCoverage/Nearby.lean) recovers a genuine zero in the same weighted chart from a nearby solution. It bounds its coordinate values by a uniform multiple of the physical distance. [Recovery](../../../JainFirst/Unconditional/MovingCompositionCoverage/Recovery.lean) and [local uniqueness](../../../JainFirst/Unconditional/MovingCompositionCoverage/Tail.lean) are therefore available on one fixed neighbourhood along the tail.

The remaining input is uniform distance on the **whole** square. [Exhaustion](../../../JainFirst/Unconditional/MovingCompositionCoverage/Exhaust.lean) follows by lower bounds on two separated windows and the energy limit. A third window with persistent positive energy would exceed that limit. The [comparison](../../../JainFirst/Unconditional/MovingCompositionCoverage/Far.lean) uses only the full-path estimates from the end analysis. The finite set of complete paths separates the three intervening and exterior intervals, and the [splice estimate](../../../JainFirst/Unconditional/MovingCompositionCoverage/Compare.lean) joins them to the compact readings. This proves eventual membership in the uniqueness neighbourhood. No uniform weighted convergence, convergence of integral classes or prior membership in a correction family is among the premises.

## Verification

Native run `1797153108932161000` checked 24 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingCompositionCoverage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1077 declarations, including 914 private ones, and checks 32 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49091263799, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49091263799/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 3702f08ef461076ac6c04a93035ea185c502d32e \
  --contribution ci/lean/contributions/moving-composition-coverage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
