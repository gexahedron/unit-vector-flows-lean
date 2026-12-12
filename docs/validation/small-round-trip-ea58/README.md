# Uniform curvature of the torus round trip

[Source 757c0b37e](https://github.com/gexahedron/unit-vector-flows-lean/commit/757c0b37ec5229302b80df35364c509055b8dac8) in [PR #339](https://github.com/gexahedron/unit-vector-flows-lean/pull/339) treats `vertex-zero--small-round-trip`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--small-round-trip), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4608-L4629) and the [implementation](../../../JainFirst/Pairwise/SmallRoundTrip.lean).

## The estimate

Write $C\geq1$ for an upper bound on the derivative in absolute value of the fixed smooth transition. Choose the endpoint threshold $\delta=\pi/(100C)$ before choosing families or parameters. Joint smoothness implies joint continuity of the longitudinal derivative. Both the perturbation and this derivative vanish at parameter zero. Compactness of $[0,1]^2\times M$ gives a positive parameter radius on which both are at most $\delta$ in absolute value. They vanish outside the longitudinal window. Take the smaller of the two radii. All three parameters can vary independently in this ball.

Each one-way Hamiltonian is bounded by $4\delta$ with longitudinal derivative bounded by $3C\delta$. Differentiating the switched paste costs at most $8C\delta$ for the derivative of the switch, in addition to the two translated derivative terms. The contraction multiplier is constant in the longitudinal coordinate. The proof includes the derivative of the relative perturbation and gives the bound $18C\delta$ throughout. This bound holds even when all three windows overlap.

The derivative vanishes outside the union of the rectangles with longitudinal intervals $[-T,1-T]$, $[T,1+T]$ and $[0,1]$. Each has area one. The norm of the continuous curvature function on the compact target is precisely the supremum of its absolute values. This norm is continuous on the strip and integrable on the union of rectangles. Consequently the supremum over finite nonnegative necks of the integral of the target maximum is at most $54\pi/100<\pi$. The theorem exports the boundedness of the full range of integrals as well as the strict inequality. This permits `le_ciSup` at each chosen neck. Without that field, a supremum in the conditionally complete real order alone would not justify the specialization. The audit passes to the closed transverse interval by equality almost everywhere.

## Application to the selected members

The theorem uses the actual [compact round trip](../../../JainFirst/Pairwise/NativeRelativeContinuationCompact.lean#L85-L94). Here is the substitution in the [selected relative datum](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean#L41-L44).

* For the original ordered data $A,B$ take the [compact families](../../../JainFirst/Unconditional/ContinuationData/Interfaces.lean#L85-L90) in the two directions. Their common target is the compact finite product of dart spheres. The family at each end is based on the stated cutoff interpolation.
* In the [admissible family](../../../JainFirst/Unconditional/ContinuationData/PerturbationCore.lean#L129-L147), `jointSmooth_perturbation` and `perturbation_zero` supply the first two conditions of `SmoothWindow`. The third follows from `tsupport_perturbation_subset` and the [source core](../../../JainFirst/Unconditional/ContinuationData/PerturbationCore.lean#L107-L108), whose longitudinal projection is $[1/4,3/4]$. In both directions `data_def` supplies the exact one-way members, including the subtraction sign.
* [The selected paste](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactSelected.lean#L114-L117) uses these same two members. Expanding [the relative perturbation](../../../JainFirst/Pairwise/NativeRelativeContinuationPerturbation.lean#L96-L103) gives `relativeRoundTrip` with the original forward family's perturbation at the fixed third parameter. Its multiplier is `relativeScale T`.

This substitution is a source review of the definitions. The compiled consumer keeps arbitrary such families and the two member equations visible. The action assumes sufficiently small endpoints as stated. It does not choose regular parameters, identify the two complexes or assert a chain homotopy.

The preceding [source a9304ab13](https://github.com/gexahedron/unit-vector-flows-lean/commit/a9304ab13b1ca778727fa81665aafa61a99bf165) already proved the numerical estimate in [run 48914102617, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48914102617/attempts/1) with [checkpoint 16593665196](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48914102617/artifacts/16593665196). This revision makes the boundedness proof available to consumers.

## Verification

Native run `1797046513559032000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/SmallRoundTripAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 26 declarations, including 23 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48926145483, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48926145483/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/small-round-trip-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 4 --memory-mib 2900 --fresh
```
