# Indices on an actual fixed continuation chain

[Source 9a860549a](https://github.com/gexahedron/unit-vector-flows-lean/commit/9a860549a3ed1c4ab099961444e9ea8a4032dc72) in [PR #386](https://github.com/gexahedron/unit-vector-flows-lean/pull/386) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/c14754288e81febd8bbd18d703fc1dddfa0ba835/blueprint/index.html#continuation-maps--chain-index-identity) `continuation-maps--chain-index-identity`.

## Statement and choices

The [moving theorem](../../../JainFirst/Unconditional/FixedContinuationChain/MovingChain.lean) and [compact theorem](../../../JainFirst/Unconditional/FixedContinuationChain/CompactChain.lean) compare an actual continuation strip with any nonempty finite matched chain containing one strip of that same selected member. Autonomous levels can occur before and after the distinguished position. The one-component chain is allowed. The order follows the compactified strip from its start to its finish. The signed difference is the source minus the sum of the levels. The theorems produce a closed class with this value and compute its Maslov index. They require no equality of the source and broken classes and no limiting assumption.

The two members in the comparison share the data, parameter, complete outer paths and positive weight. No change of coefficient field or character enters the computation. Each proof supplies the identity for any common assignment of reference caps on full paths with the retained endpoint data. Restricting to caps depending only on the path is allowed. Interior terms occur with opposite signs. The same cancellation removes the two exterior terms in the difference.

## Moving data

Use [the fixed member predicate](../../../JainFirst/Unconditional/FixedContinuationEnergy/KChart.lean) at the retained represented zero. Its derivative in the weighted state variable gives the assigned integer. The [transfer to the actual solution](../../../JainFirst/Unconditional/FixedContinuationChain/KActual.lean) uses equality of the original collared class. For each endpoint strip the [autonomous calculation](../../../JainFirst/Unconditional/FixedContinuationChain/Autonomous.lean) inserts the actual map at neck zero and uses the original profile's level index. The starting profile can be obtained from [the retained selection](../../../JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean). This includes the empty stage. The constant clock records the correct endpoint graph even for levels on the intermediate profile.

The [common correction](../../../JainFirst/Unconditional/FixedContinuationChain/CommonCost.lean) is chosen before the source and the levels are read. It depends only on the boundary clock and full parametrized chord. The [weighted square calculation](../../../JainFirst/Unconditional/FixedContinuationChain/NormalizedSquare.lean) reads both physical boundary traces and accounts for the change of determinant angle when the shear is restored. The [prism calculation](../../../JainFirst/Unconditional/FixedContinuationChain/PieceChain.lean) cancels the internal corrections and compares classes on the genuine fixed Lagrangian graph. For the sewn parametrization the transverse correction is [a function of the same end data](../../../JainFirst/Unconditional/FixedContinuationChain/Transverse.lean), and [sewn_eq](../../../JainFirst/Unconditional/FixedContinuationChain/Sewn.lean) identifies both signed contributions.

## Compact data

Use the [actual compact index attachment](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactActualStates.lean) for the comparison strips. The [autonomous chart](../../../JainFirst/Unconditional/FixedContinuationChain/CompactOrdinary.lean) realizes the endpoint equation as the zero member of an identity continuation. It proves equality of the physical residual on the whole coordinate region, equality at the original map and equality of the Fredholm derivative index at the given weight. It uses the supplied end jets and spectral bounds. No onto assumption determines the index.

At a junction the complete path and the differential of its limiting Hamiltonian flow are identical. In particular an interior junction between an autonomous and a selected strip may join opposite faces. The [unitary comparison](../../../JainFirst/Unconditional/FixedContinuationChain/CompactJunction.lean) covers this case. [Simultaneous frames](../../../JainFirst/Unconditional/FixedContinuationChain/CompactFraming.lean) read the same restored planes. The [winding calculation](../../../JainFirst/Unconditional/FixedContinuationChain/CompactWinding.lean) uses the original labelled squares. It yields the [closed class and index identity](../../../JainFirst/Unconditional/FixedContinuationChain/CompactSummation.lean). The compact theorem is uniform in the comparison family, so it applies separately to every retained compact direction. It does not assert any compact homotopy count.

## Compatibility

Importing the moving identity section together with the retained comparison chart exposed conflicting automatically generated instance names. Six finite-parameter modules now explicitly name the trace atlas and its smoothness instance. Removing just those names restores the earlier sources byte for byte. All six modules are included as owned implementation roots in the fresh replay.

## Verification

Native run `1797109214926136000` checked 55 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/FixedContinuationChain/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 3964 declarations, including 3294 private ones, and checks 164 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49025646204, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49025646204/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base c14754288e81febd8bbd18d703fc1dddfa0ba835 \
  --contribution ci/lean/contributions/fixed-k-chain-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
