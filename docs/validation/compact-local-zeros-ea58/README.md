# Native zero charts for the three compact round trips

[Source 8e17dbb4d](https://github.com/gexahedron/unit-vector-flows-lean/commit/8e17dbb4d3ea2dbc9cc575c4b8daf9b6a936414e) in [PR #346](https://github.com/gexahedron/unit-vector-flows-lean/pull/346) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#compact-comparisons--parameter-local-zeros) `compact-comparisons--parameter-local-zeros`.

## Application to the retained families

Fix the graph, the proper stage s and the edge e. The forward and reverse families and their parameters bf, br have already been chosen in each comparison. In [the two graph theorems](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L349) the middle datum B can be any of these fixed middle members. For the incoming and outgoing auxiliary spheres use the same end family Q at p, at the incoming sphere and outgoing sphere indices respectively. For the ordinary torus use the original ordinary stage member at s. The spectral and rate bounds are taken at the common weight δ. The full chord functions, brane supports, and unaltered candidate data occur in the types. There is no operation on coefficient characters or caps.

Fix a solution at p₀ = (τ₀,c₀). [The argument with an endpoint supplier](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L269) opens the original compact Fredholm existence proof once. It uses exactly those embeddings, solution and section P for the whole chart, including the state derivative and neck index. Equality of the underlying maps and supports transports the conclusion back to the original graph problem. The [local theorem](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L106) also applies directly to any retained such P. There is no continuity requirement on the selection of P as the centre changes.

## Topology and both directions

* In a jointly open neighbourhood of the native point, fixed-trace recovery on the original tube converts each nearby solution to weighted coordinates. This uses full end jets at the candidate’s own parameters. Smallness is tested on the physical readout.
* Conversely a completed zero in the original region satisfies the weak equation, is smooth in the interior and at both boundary tracks, has the required full ends, and has finite energy by the anchored longitudinal estimate. This direction includes states in the completion.
* The bounded-value factorization uses the state Fredholm operator of P. Its closed range and finite kernel give the local inverse estimate on zeros. Together with the continuous physical inverse on tube values this gives the homeomorphism, with pointwise readout (τ,c,map). The weighted open set is contained in the original region times the neck neighbourhood.
* [The conversion to OriginalZeroChart](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L220) keeps the entire point. [Time restriction and overlap](../../../JainFirst/Unconditional/RelativeHomotopyChartCover/NativeTransitions.lean#L61) allow any subset of times, including [0,∞), and any common restriction of the native carrier. In particular at zero one restricts the open chart of the extended family. The transition between two choices of coordinates preserves the actual native point even when the state spaces differ.

These are local charts. Transversality and the global choice of a regular parameter have separate obligations.

## Verification

Native run `1797073573842482000` checked 8 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZerosAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 168 declarations, including 125 private ones, and checks 25 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48966755847, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48966755847/attempts/1) tracks the Linux replay of the exact source. The evidence uses the completed native run. The earlier [source 6631157b0](https://github.com/gexahedron/unit-vector-flows-lean/commit/6631157b08972912c03b09650277b771f1b1c87d) has [run 48922749569, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48922749569/attempts/1) and a [dependency checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48922749569/artifacts/16603062501). The present proof includes the native chart interface and overlap theorem.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/compact-local-zeros-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5800 --fresh
```
