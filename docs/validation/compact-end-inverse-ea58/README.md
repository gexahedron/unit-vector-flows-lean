# The inverse on the compact end-breaking slice

[Source 17a11ed17](https://github.com/gexahedron/unit-vector-flows-lean/commit/17a11ed1722c65f2a9136d4669d84ed6a67f392c) in [PR #475](https://github.com/gexahedron/unit-vector-flows-lean/pull/475) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/a9a9aa0d96c681c8731f7f2146480d5b9c7f3c81/blueprint/index.html#compact-homotopies--end-breaking-uniform-inverse) `compact-homotopies--end-breaking-uniform-inverse`.

## What is uniform

[The v2 contraction argument](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1430-L1466) fixes the finite list, the full matching chords and parametrized representatives before taking a bound. [The compact application](../../../JainFirst/Unconditional/CompactEndInverse/Paper.lean) quantifies over any such finite family in the [three based rows](../../../JainFirst/Validation/OriginalCompactPaperBasedTrips.lean). It allows arbitrary repetitions of a row and both possible ends. It uses the two sphere bases at end indices 2 and 0, and the ordinary torus. [The regularity argument](../../../JainFirst/Unconditional/CompactEndInverse/Rows.lean) applies the three conclusions of the [simultaneous relative selection](../../../JainFirst/Validation/OriginalCompactPaperRegularParameter.lean) at precisely those bases. The chosen six members and the same three coordinates of the relative tuple stay fixed.

The central member is at a strictly positive parameter and has measured index −1. The nonstationary autonomous strip has measured index 1. [The index statements](../../../JainFirst/Unconditional/CompactEndInverse/Measured.lean) use the signed class of the original parametrized square and the full end paths with their flows. A comparison on that one class fixes the measured integer even when the regularity chart represents a displaced zero. No choice of a particular chart or of another weight is an input to the index conditions.

For each choice of [frames](../../../JainFirst/Unconditional/CompactEndFrames/Selected.lean) and [physical test](../../../JainFirst/Unconditional/CompactEndPhase/Paper.lean), [Holds](../../../JainFirst/Unconditional/CompactEndInverse/Estimate.lean) applies to the actual derivative of the joint equation at zero. [The inverse assertion](../../../JainFirst/Unconditional/MovingEndInverse/Weighted.lean) exhibits an equivalence from the kernel of that test times the real line to the original weighted target. Its forward map equals the derivative composed with the inclusion. It bounds the operator norm of the inverse. The finite family argument gives one positive bound and one eventual interval, including for the empty list. A further finite intersection applies across stages.

## The components and the splice

[The marked central member](../../../JainFirst/Unconditional/CompactEndInverse/Marked.lean) comes from the regular fibre. [The displaced linearization](../../../JainFirst/Unconditional/CompactEndInverse/Current.lean) uses the state representing this actual zero. Regularity, the measured index and the parameter column give an invertible joint map there. [The column comparison](../../../JainFirst/Unconditional/CompactEndInverse/Columns.lean) transports the original length derivative to the glued equation. It vanishes on the two tails.

[The autonomous chart](../../../JainFirst/Unconditional/CompactEndInverse/OrbitChart.lean) retains its signed index, full spectral window and surjectivity. [The physical translation](../../../JainFirst/Unconditional/CompactEndInverse/Weighted.lean) gives a weighted kernel vector for the genuine Hamiltonian equation. [Its decay](../../../JainFirst/Unconditional/CompactEndInverse/Decay.lean) follows from the actual two end jets. [The frame transfer](../../../JainFirst/Unconditional/CompactEndInverse/Transfer.lean) identifies its reading by the prescribed test in the reference tube. The pairing is exactly one. This permits different trivializations of that direction in the two charts.

[The middle patch](../../../JainFirst/Unconditional/CompactEndInverse/Stationary.lean) uses the Hamiltonian flow of the shared chord, its two transported boundary planes and the sign of the weight on the appropriate end. [The three patch estimates](../../../JainFirst/Unconditional/CompactEndInverse/Combine.lean) give the sliced joint inverse on the long strip. [The application at a breaking](../../../JainFirst/Unconditional/CompactEndInverse/Inverse.lean) uses the one-dimensional kernel from the measured orbit index. The test removes that direction, and the central real displacement remains free.

The result gives the analytic estimate for the specified finite carrier. Proving that the complete list used in the global count is finite and exhausts all ends is a further part of the based homotopy argument. The separate coverage action concerns the nonlinear correction for each given breaking.

## Verification

Native run `1797168875329281000` checked 46 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactEndInverse/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1980 declarations, including 1637 private ones, and checks 93 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49116159348, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49116159348/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base a9a9aa0d96c681c8731f7f2146480d5b9c7f3c81 \
  --contribution ci/lean/contributions/compact-end-inverse-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
