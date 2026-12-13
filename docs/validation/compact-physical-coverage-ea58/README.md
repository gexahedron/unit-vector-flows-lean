# Coverage by the original corrections at a fixed continuation breaking

[Source c8f7cf9df](https://github.com/gexahedron/unit-vector-flows-lean/commit/c8f7cf9df1c6827bcea2f2da6a9fb9c703894f0e) in [PR #504](https://github.com/gexahedron/unit-vector-flows-lean/pull/504) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/04e6c87befbe14339c263d6f1f4eac67a4488984/blueprint/index.html#continuation-maps--breaking-coverage) `continuation-maps--breaking-coverage`.

## Witnesses and quantifiers

[The paper theorem](../../../JainFirst/Unconditional/FixedContinuationCoverage/Paper.lean) treats the nine constructors of the retained problem. At a fixed comparison it keeps the original parameter, the full endpoint paths, the gluing chart, the two parametrized components, the chosen frames and the boundary traces. [CompactCoverage](../../../JainFirst/Unconditional/FixedContinuationCoverage/Compact.lean) and [MovingCoverage](../../../JainFirst/Unconditional/FixedContinuationCoverage/Moving.lean) quantify over each correction on the same physical slice. They include both placements of the autonomous strip.

For a finite family the [choice theorem](../../../JainFirst/Unconditional/FixedContinuationCoverage/Choose.lean) takes the inverse on each of the retained slices and the corresponding decay of the center residual. It chooses the corrections before any approaching sequence. [Reading a member](../../../JainFirst/Unconditional/FixedContinuationCoverage/Supplied.lean) retains its exact state and agrees with the prescribed functional above both thresholds. This separates the construction of the inverses from the coverage assertion.

## Exact membership

[Normalization](../../../JainFirst/Unconditional/FixedContinuationCoverage/Return.lean) changes only the escaping length. Its difference from the absolute value of the original shift tends to zero and the phase of the shifted native map vanishes. The central reading is fixed. [Both signed applications](../../../JainFirst/Unconditional/FixedContinuationCoverage/Signed.lean) use smooth readings on compact windows and convergence of the energy to the sum to obtain uniform convergence on the compactified strip to the preglue at those lengths.

[Native recovery](../../../JainFirst/Unconditional/FixedContinuationCoverage/Capture.lean) gives a small bound on the coordinate values. The physical phase pulls back on the full region and the original equation gives a zero there. Value uniqueness identifies its state with the selected correction. [The resulting equality](../../../JainFirst/Unconditional/FixedContinuationCoverage/Visit.lean) holds on the whole square for all sufficiently late terms, beyond any prescribed bound. There is no assumption of convergence in weighted norm or of stabilization of the integral classes.

## Compact comparisons with coupled endpoints

The [outgoing comparison](../../../JainFirst/Unconditional/CompactCompositionFrames/Outgoing.lean#L51-L77) requires a family whose end flow may mix both sphere factors. In [Control](../../../JainFirst/Unconditional/CompactPhysicalCoverage/Control.lean) the endpoint data give complete limits for each autonomous equation, and confinement gives convergence to the preglue after normalization. This argument requires compact embedded Lagrangian boundaries, nondegenerate endpoint flows and finite sets of full chords. The weights provide endpoint jet estimates at the original rate.

[Coordinate recovery](../../../JainFirst/Unconditional/CompactPhysicalCoverage/Near.lean) uses the branes to recover the boundary traces on the very frames of [the coupled collar](../compact-physical-collar-ea58/README.md). The actual readout and its vertical derivative at the centre, with the ambient difference in the original weighted space, give the coordinate bound. [Both coverage statements](../../../JainFirst/Unconditional/CompactPhysicalCoverage/Cover.lean) quantify over every allowed physical slice and all corrections on that slice. In particular they apply immediately to the one chosen by the sliced inverse using the corresponding residual estimate. No new collar, phase or comparison parameter is selected when a sequence arrives.

The [nine-case audit](../fixed-continuation-coverage-ea58/audit.txt) and the [coupled collar audit](../compact-physical-collar-ea58/audit.txt) cover the inputs reused here.

The independent input comparison verified 107,963 inherited digests for the coupled application. The earlier nine-case proof at [c9412f851](https://github.com/gexahedron/unit-vector-flows-lean/commit/c9412f85197682152ade8add31433d26f9d9d4d8) passed its own fresh native audit. Its [Linux replay, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49141856583/job/151168404129) timed out with exit 124 in the dependency build. The last reported success was `TauCeti.Geometry.Manifold.DeRham.Integration.Surjective` at 18,696 of 18,794. No owned root was reported failing. [Checkpoint 16699955064](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49141856583/artifacts/16699955064) contains partial progress only.

## Verification

Native run `1797198857979468000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactPhysicalCoverage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 208 declarations, including 180 private ones, and checks 10 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49169005215, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49169005215/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 04e6c87befbe14339c263d6f1f4eac67a4488984 \
  --contribution ci/lean/contributions/compact-physical-coverage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
