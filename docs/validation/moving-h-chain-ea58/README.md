# Fixed state indices on a matched moving homotopy chain

[Source d7f0633d3](https://github.com/gexahedron/unit-vector-flows-lean/commit/d7f0633d38c7a4c9bb60185a06b550a4c7acdd8b) in [PR #389](https://github.com/gexahedron/unit-vector-flows-lean/pull/389) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/9a860549a3ed1c4ab099961444e9ea8a4032dc72/blueprint/index.html#continuation-homotopies--parameter-chain-index-identity) `continuation-homotopies--parameter-chain-index-identity`.

## Statement and parameters

[FiniteMovingLevel](../../../JainFirst/Unconditional/MovingHomotopyChain/FiniteLevel.lean) is a predicate on the complete exterior paths with their graph parameters, the signed class and the integer index. It requires an actual strip of the translated data and the chosen native section there. The integer is the index of its derivative in the weighted state variable with the neck and relative parameter held fixed. The class uses the original collared strip. The construction works for any nonnegative neck, including zero.

[The chain comparison](../../../JainFirst/Unconditional/MovingHomotopyChain/MatchedLevels.lean) fixes the graph, incidence enumeration, radius, edge, height data, both endpoint families, proper stage, selected cylindrical datum, two comparison members, relative parameter and weight before considering the two sides. Take the direction based at the incoming pair for the required retraction. The result holds in both directions. The proper stage can be empty. There is no regularity or limit assumption on a supplied chain beyond the actual chart and endpoint selections already needed to read the indices.

## Checking the two alternatives

A finite chain contains one such homotopy strip with a possibly different neck and the very same relative parameter. A split chain contains the initial comparison and its opposite in that order. Both allow arbitrary autonomous levels. The face at the start of the square occurs first in the enumeration. Full path equalities include the boundary clock and identify every intermediate cap. Thus the endpoints automatically determine the permitted graph for the autonomous strips. A single finite level and the pair with no autonomous insertions are included.

For each alternative the proof constructs one common end correction before reading the source and all the levels. The [chosen derivative calculation](../../../JainFirst/Unconditional/FixedContinuationChain/HActual.lean) uses the original state derivative at the specified parameter. The [autonomous calculation](../../../JainFirst/Unconditional/FixedContinuationChain/Autonomous.lean) identifies the retained level index at the zero-neck representation, with its constant-clock collar. The [chain calculation](../../../JainFirst/Unconditional/FixedContinuationChain/PieceChain.lean) then gives the original closed class and its Maslov index. The displayed equality holds with every common choice of caps. In particular use the [transverse correction](../../../JainFirst/Unconditional/FixedContinuationChain/Transverse.lean) and [sewn class formula](../../../JainFirst/Unconditional/FixedContinuationChain/Sewn.lean) if the chosen parametrization uses those end corrections.

This identity precedes taking limits or evaluating any coefficient character. It applies to the selected data of the extraction without changing those choices. Compact homotopies have a separate action.

## Verification

Native run `1797109844098223000` checked 3 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingHomotopyChain/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 243 declarations, including 178 private ones, and checks 4 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49026763599, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49026763599/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 9a860549a3ed1c4ab099961444e9ea8a4032dc72 \
  --contribution ci/lean/contributions/moving-h-chain-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 5400 --fresh
```
