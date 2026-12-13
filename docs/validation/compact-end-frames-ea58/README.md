# Uniform frames for the compact end equations

[Source 4f20d8ddd](https://github.com/gexahedron/unit-vector-flows-lean/commit/4f20d8ddd8e246b0cb20028ae49520666ccb4484) in [PR #468](https://github.com/gexahedron/unit-vector-flows-lean/pull/468) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/e8c830b017f6d17f2f199341fd28b6b5922ad1d3/blueprint/index.html#compact-homotopies--end-breaking-uniform-frames) `compact-homotopies--end-breaking-uniform-frames`.

## Application to the proof

[The selected application](../../../JainFirst/Unconditional/CompactEndFrames/Paper.lean) uses the [three based trips](../../compact-bases-20261213.md) in their specified order. They are `RW IW bt' bt c.1`, `RO IO bo bo' c.2.1` and `IU RU bu' bu c.2.2`. The [configuration](../../../JainFirst/Unconditional/CompactEndResidual/Breaking.lean) is the very same one as in the residual estimate. Its positive parameter, shared full chord, relative solution and autonomous representative are arbitrary. This includes each retained index −1 and index-one pair. No regularity of another pair or reparametrization of this one is required.

The [frame choice](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1627-L1661) needs uniform domains at late necks and a fixed exterior formula on each component. The Lean construction uses ambient transport and a natural fibre readout. The chart at the common chord comes from the outer end, and the branes are the very ones used by the common weight on the trip. The first-jet bounds come from the full jets of the actual two components. [The shift identities](../../../JainFirst/Unconditional/CompactEndFrames/Shift.lean) are identities of compactified maps. For neck length L the centered splice at L/2 is evaluated at s + L/2 on the negative end or s − L/2 on the positive end. Translating its actual frame preserves the derivative bounds on the entire strip. The two transports selected before L varies are recorded with their exterior formulas.

## Parameter and common tube

The [uniform sections](../../../JainFirst/Unconditional/CompactEndFrames/Sections.lean) are chosen on one compact set of features and first jets, with one positive radius and one natural fibre readout. Both trace sets lie in the images of the original embeddings. At each neck the center and frame, and hence both trace planes and the completed weighted source, are independent of the scalar increment. The lower and upper branes here are fixed. The compact equation uses no moving planar boundary.

For the [interior parameter](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3021-L3041), the family fixes the selected relative parameter and replaces the interior length t by t + σ. The [restored section](../../../JainFirst/Unconditional/CompactEndFrames/Restored.lean) adds back the centre residual after subtracting the reference coefficient. Exact exterior data allow one bounded clock at t. On the smooth core the resulting L4 representative is the weighted, framed native residual at t + σ for every |σ| < 1. Smoothness is established on the completed tube region. [The endpoint of the construction](../../../JainFirst/Unconditional/CompactEndFrames/Selected.lean) identifies the zero-increment equation there on the core, gives the common radius and jet bound and provides a positive interval on which t + σ stays positive. It may be shrunk to half that interval as in the manuscript. This step leaves the phase, inverse and coverage statements to their own actions.

## Verification

Native run `1797162456787264000` checked 12 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactEndFrames/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 411 declarations, including 274 private ones, and checks 32 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49105742068, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49105742068/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base e8c830b017f6d17f2f199341fd28b6b5922ad1d3 \
  --contribution ci/lean/contributions/compact-end-frames-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
