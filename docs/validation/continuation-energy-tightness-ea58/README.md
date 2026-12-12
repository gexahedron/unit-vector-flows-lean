# Low-index continuation energy tightness

The [public theorem](../../../JainFirst/Floer/ContinuationEnergyTightness.lean) proves `continuation-maps--energy-tightness` as recorded at [9f96d2d75](https://github.com/gexahedron/unit-vector-flows-lean/commit/9f96d2d759052550e9299ee46d943469e42ba09a). [Source commit 636af85ff](https://github.com/gexahedron/unit-vector-flows-lean/commit/636af85ff218d9a12ebcce7b64a6f3ae101a80d0) is in [PR #328](https://github.com/gexahedron/unit-vector-flows-lean/pull/328).

## Original contract

The [low-index calculation](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1043-L1089) compares the energy of the original sequence with the sum for the same matched levels. The [compiled contract check](../../../JainFirst/Floer/ContinuationEnergyTightnessAudit.lean) states the application separately with an explicit remainder tending to zero, equality eventually, and a single numerical threshold for all later indices. It checks both `Floer.openStrip` and `Floer.closedStrip` from [StripDomain](../../../JainFirst/Floer/StripDomain.lean). The former gives the integral in [ContinuationStrip.energy](../../../JainFirst/Floer/ContinuationEnergy.lean). The latter covers the filled-level convention.

| Original requirement | Check against the elaborated theorem |
| --- | --- |
| Finite family of integrable densities | The index type is any `Fintype`, including the empty type. The conclusion even holds for signed densities. |
| Fixed finite exceptional sets | Each level has its own set. A compact exhaustion of its complement captures the whole integral because finite sets are null. |
| Pairwise separation | Bounds on the first coordinates imply eventual disjointness of all translated compact sets at once. |
| Local integral convergence | The shift inside the integral is exactly addition of `(a i n, 0)`. Translation invariance identifies it with integration over the corresponding image in the original sequence. |
| Total energy and index bound | The limit is the level sum plus π times the integer defect. Evenness and the upper bound of one imply a nonpositive defect. |
| Eventual remainder below every positive tolerance | A single exhaustion index works for the finite sum. For the resulting fixed family, the outside integral tends to the total limit minus the captured sum. This is strictly below the tolerance. There is no further subsequence. |

For a negative defect, taking the tolerance to be the negative of π times the defect would give a negative outside integral. The supporting theorem `even_energy_defect_eq_zero` rules this out for nonnegative source densities. Neither theorem assumes that the defect vanishes. The application still requires the separate chain-index comparisons and transition integrals. No geometric extraction, gluing estimate or full conjecture is claimed here.

## Evidence review

A fresh run on the committed source rebuilt both owned roots with warnings treated as errors. A separate check compared the sources with the Git blobs and the plan, rehashed the recorded inputs, outputs and logs, and verified that the audit imported the fresh implementation. The only inherited project module was the unchanged strip domain, used solely by the audit. The scalar implementation imports Mathlib directly.

The [transcript](audit.txt) gives the two public types and all ten declarations from the implementation, including eight private declarations. The recursive axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`. The [receipt](checked.json) records the source, compiler, commands' inputs and output fingerprints. The independent [Linux run 48898504415, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48898504415/attempts/1) passed on the PR merge checkout `d3d12435bb4f07198d33bbe745a303a6eb81150d`. Both source hashes match the committed roots. The [fresh Linux log](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48898504415/job/150383177324) reproduces the complete local transcript line for line after removing timestamps and trailing whitespace. The [portable checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48898504415/artifacts/16582052170) has inner archive SHA256 `533e7dca0f3068264f8f1304f7b8117fbb8e396c1f6c50fcf7d28ce34a4675e1`. No failing root remains.

Reproduce from the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 9f96d2d759052550e9299ee46d943469e42ba09a \
  --contribution ci/lean/contributions/continuation-energy-tightness-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh
```
