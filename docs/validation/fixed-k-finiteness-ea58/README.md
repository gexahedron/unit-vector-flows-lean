# The moving composition estimate on the full finite carrier

[Source 4e3d78143](https://github.com/gexahedron/unit-vector-flows-lean/commit/4e3d781432e62fa87f4c2e392a5889e9abafa847) in [PR #400](https://github.com/gexahedron/unit-vector-flows-lean/pull/400) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/2c641c350fa3011eff4a7116895359bbcec5f21a/blueprint/index.html#continuation-homotopies--composition-preglue-error) `continuation-homotopies--composition-preglue-error`.

## Where the finiteness enters

In [the revised proof](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2313-L2349) the relative term decays like $e^{-T}$ on two translated windows. [The weight selection](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Weight.lean) adds 1 to the list of upper bounds before making the original packet choice. Both profiles, the regular stage parameters and the later continuation data therefore use one weight $0<\delta<1$.

Fix a proper stage, possibly empty, and take either order of the two comparison families. The [carrier](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Pairs.lean) ranges over all outer chords and one complete common chord. Passing to the opposite lower track changes only the proof of its boundary condition. Each factor is the native fixed comparison fibre with the actual state derivative of index zero at $\delta$. Each strip has a prescribed position. No translation quotient or phase choice enters the pair.

[The finiteness proof](../../../JainFirst/Unconditional/FixedContinuationFiniteness/MovingFinite.lean) starts with any sequence of solutions in one such fibre. It uses its fixed-index energy bound and one ordered extraction with all matched levels. On that same subsequence, [the energy identity](../../../JainFirst/Unconditional/FixedContinuationFiniteness/EnergyIdentity.lean) reads

$$
\lim_n E(u_n) = \sum_j E(v_j)-\pi\sum_j k_j .
$$

Indeed, the fixed comparison contributes the [central transition integral](../../../JainFirst/Unconditional/FixedContinuationFiniteness/BandLimit.lean). The autonomous levels have zero transition term. The cap corrections depend on the clock value and full path, so [adjacent terms cancel](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Cancellation.lean). The [fixed chain index identity](../../../JainFirst/Unconditional/FixedContinuationFiniteness/ChainArea.lean) evaluates the remaining signed class with the original cylindrical area map. The source index is zero. All $k_j$ are nonnegative by regularity, and the index of a nonstationary autonomous level is positive.

The [lower bound for the energy](../../../JainFirst/Unconditional/FixedContinuationFiniteness/EnergySum.lean) therefore forces every index to vanish. All the energy is central. A positive charge on a shrinking disc or an escaping window would contradict [convergence of the total mass](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Exhaust.lean). Finiteness of the chords and connectedness of a ray fix the correct full chord on each tail. This gives [convergence on the entire compactified square](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Square.lean). The actual central derivative is onto with index zero. [Local inversion and the fixed-parameter chart](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Isolation.lean) isolate its map in the native fibre. The extracted sequence is eventually constant. An infinite fibre would contain an injective sequence. This argument precedes all counts of ends in dimension one.

## The selected preglue and its residual

[Existence](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Composition.lean) uses the simultaneous chart at the middle chord. [The application](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Application.lean) works for every family of maps with this literal splice formula, so a later frame construction can keep its own chart and maps. It verifies smoothness on the closed strip, both moving and fixed boundary conditions, both full faces and both translated exterior formulas.

For one pair the [physical estimate](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Row.lean) uses the end jets of the two selected solutions at the common chord and [the three-region estimate](../../../JainFirst/Validation/HomotopyCompositionResidual/PhysicalMemLp.lean). For the lesser positive end rate $\mu$, the splice contributes exponential decay with rate $\mu$. The translated windows contribute rate $1-\delta$. Both use the same fixed relative parameter. The theorem supplies an actual weighted $L^4$ class and controls its norm. [Finite aggregation](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Uniform.lean) takes the minimum of the rates and maxima of the constants and thresholds, with defaults if the carrier is empty.

Consequently there are $\kappa>0$, $C\ge0$ and $T_0\ge0$ such that at every $T\ge T_0$ all these preglues satisfy the boundary conditions and
$$
\| e^{\delta |s|} \mathcal F_{H_{T,c}}(U_{b,T}) \|_{L^4} \le C e^{-\kappa T}.
$$
The estimate is physical. Uniform frames, uniform inverses and coverage remain separate actions.

## Verification

Native run `1797115871556417000` checked 36 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 2436 declarations, including 1997 private ones, and checks 72 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49036744935, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49036744935/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 2c641c350fa3011eff4a7116895359bbcec5f21a \
  --contribution ci/lean/contributions/fixed-k-finiteness-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
