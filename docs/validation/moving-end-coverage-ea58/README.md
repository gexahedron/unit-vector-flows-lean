# Coverage of the selected moving homotopy ends

[Source 0426d33eb](https://github.com/gexahedron/unit-vector-flows-lean/commit/0426d33eb3a306e078efe7cbf2b6777821b61cc0) in [PR #471](https://github.com/gexahedron/unit-vector-flows-lean/pull/471) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36c419a5051e9fa93179817e1c69b80f9f9fe7a/blueprint/index.html#continuation-homotopies--end-breaking-coverage) `continuation-homotopies--end-breaking-coverage`.

## Original assertion

The [selected application](../../../JainFirst/Unconditional/MovingEndCoverage/Application.lean) treats an arbitrary proper stage and either of the two comparison directions. The original weight packet, regular stage, selected members and regular relative parameter are fixed. The [inverse theorem](../../../JainFirst/Unconditional/MovingEndInverse/RetainedInverse.lean) supplies a common regular autonomous profile. For every choice of representatives on that profile the proof selects the natural frame families of both signs, then applies the inverse theorem to those exact families. Both the index minus one member and the chosen index one strip occur in the [original configuration](../../../JainFirst/Unconditional/MovingEndInverse/Configs.lean).

[Coverage](../../../JainFirst/Unconditional/MovingEndCoverage/Covers.lean) is quantified over all approaching sequences. Its inputs are nonnegative parameters tending to the positive interior parameter, smooth convergence on the central and escaping windows, and convergence of the physical energies to the sum of the two component energies. These are the readings of the broken limit in [v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3153-L3171). No coordinate or global closeness premise is supplied. For each lower bound on the neck, every sufficiently late term has the exact physical map and homotopy parameter of the chosen correction at some neck beyond that bound.

## Choice and uniqueness of the correction

The [joint equation](../../../JainFirst/Unconditional/MovingEndCoverage/Solve.lean) retains its center residual and uses the actual increment of the homotopy parameter. The weighted jet places that scalar only on the fixed slab where the coefficients can vary. The two exterior equations are exact. A first-order factorization on the smooth core extends by density to the completed domain. Its error bound uses the uniform coordinate values and the norm of the difference of the full joint jets.

[The contraction](../../../JainFirst/Unconditional/MovingEndCoverage/Newton.lean) provides both existence on the small slice and uniqueness for every other zero there with sufficiently small coordinate values. [The tail](../../../JainFirst/Unconditional/MovingEndCoverage/Tail.lean) fixes the corrections at every sufficiently large physical neck before the sequence is considered, keeps the parameter positive, and tends to zero in the weighted product norm. The physical observation is normalized on the given representative.

## Reading an approaching solution

[Normalization](../../../JainFirst/Unconditional/MovingEndCoverage/Recenter.lean) changes the absolute value of the escaping shift by an amount tending to zero. The test support is fixed on the autonomous plateau. The [frame comparison](../../../JainFirst/Unconditional/MovingEndCoverage/Agreement.lean) uses naturality and the actual change of frame, so it remains valid when those frames differ. It gives the needed exact pullback of the physical test on a common small ball.

[Energy exhaustion](../../../JainFirst/Unconditional/MovingEndCoverage/Mass.lean) controls every window escaping both components. The finite set of full chord paths and the two smooth limits give uniform comparison on the remaining intervals and both outer tails. The [distance estimates](../../../JainFirst/Unconditional/MovingEndCoverage/Distance.lean) use the recentered neck. [Undoing the moving shear](../../../JainFirst/Unconditional/MovingEndCoverage/Shear.lean) preserves convergence on the entire square.

The [weighted difference jet](../../../JainFirst/Unconditional/MovingEndCoverage/BackJet.lean) and exact traces give a smooth state on the original tube. Its coordinate values tend uniformly to zero. The normalized phase is zero, and the original residual vanishes at the given parameter difference. [Uniqueness](../../../JainFirst/Unconditional/MovingEndCoverage/Unique.lean) now identifies both coordinates with the same correction as in [the end argument in v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3192-L3205). The neck tends to infinity, giving the asserted cofinality. Constructing the global homotopy identity still requires the separate count argument.

## Verification

Native run `1797164155807121000` checked 55 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingEndCoverage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 3107 declarations, including 2730 private ones, and checks 108 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49108397432, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49108397432/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base a36c419a5051e9fa93179817e1c69b80f9f9fe7a \
  --contribution ci/lean/contributions/moving-end-coverage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
