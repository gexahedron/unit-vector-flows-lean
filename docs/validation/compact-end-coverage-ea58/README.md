# Coverage of the compact homotopy ends on the three original bases

[Source c29f7775e](https://github.com/gexahedron/unit-vector-flows-lean/commit/c29f7775ec8a4b9ed6e0e43d460be277d6116308) in [PR #477](https://github.com/gexahedron/unit-vector-flows-lean/pull/477) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/a3ebcb385470ec0b1186038db870937db271532f/blueprint/index.html#compact-homotopies--end-breaking-coverage) `compact-homotopies--end-breaking-coverage`.

## Retained data

The [selected application](../../../JainFirst/Unconditional/CompactEndCoverage/Paper.lean) uses the [three based trips](../../../JainFirst/Validation/OriginalCompactPaperBasedTrips.lean) at the incoming sphere, outgoing sphere and ordinary torus. It takes the three regularity conclusions of [one parameter choice](../../../JainFirst/Validation/OriginalCompactPaperRegularParameter.lean) on precisely those bases. The central strip has positive finite parameter and measured index −1. The nonstationary autonomous strip has measured index 1. Their full paths match and their original parametrizations are fixed.

For either sign the theorem supplies a frame family and a physical test and applies to every such choice. [The inverse](../../../JainFirst/Unconditional/CompactEndInverse/Paper.lean) is specialized to this configuration. [The joint estimate](../../../JainFirst/Unconditional/CompactEndCoverage/Bounds.lean) keeps the parameter column of the weighted jet on the fixed slab where the coefficients vary. [The correction](../../../JainFirst/Unconditional/CompactEndCoverage/Solve.lean) uses the original center residual and one slice on the autonomous strip. The state and the actual parameter increment are both unknowns. The [tail](../../../JainFirst/Unconditional/CompactEndCoverage/Tail.lean) selects them at every sufficiently large neck before considering the approaching sequence.

## Coverage in the original coordinates

[The coverage assertion](../../../JainFirst/Unconditional/CompactEndCoverage/Coverage.lean) uses smooth readings on the fixed and escaping windows, convergence of the parameters and convergence of the energies to the sum. [Normalization](../../../JainFirst/Unconditional/CompactEndCoverage/Normalize.lean) changes the absolute value of the escaping shift by an amount tending to zero. The central window is fixed. [Energy exhaustion](../../../JainFirst/Unconditional/CompactEndCoverage/Mass.lean) and [uniform comparison](../../../JainFirst/Unconditional/CompactEndCoverage/Whole.lean) give convergence to the preglue at the normalized length, including both tails.

[Recovery](../../../JainFirst/Unconditional/CompactEndCoverage/Coordinates.lean) uses the weighted difference jet and the exact boundary traces. [Uniqueness](../../../JainFirst/Unconditional/CompactEndCoverage/Capture.lean) identifies both the parameter and the whole physical map with the selected correction. The normalized length tends to infinity, giving eventual membership beyond every prescribed lower bound as in [v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3192-L3205). No assumption on convergence of integral classes is used. Counting the ends to obtain the based identities remains a separate action.

## Verification

Native run `1797170983216326000` checked 19 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactEndCoverage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1048 declarations, including 843 private ones, and checks 38 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49119718167, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49119718167/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base a3ebcb385470ec0b1186038db870937db271532f \
  --contribution ci/lean/contributions/compact-end-coverage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
