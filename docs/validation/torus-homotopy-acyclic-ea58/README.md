# Acyclicity for the based homotopy error

[Source b100797f2](https://github.com/gexahedron/unit-vector-flows-lean/commit/b100797f2f281592107ce30baed812a6ed046d22) in [PR #349](https://github.com/gexahedron/unit-vector-flows-lean/pull/349) treats `vertex-zero--nilpotent`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--nilpotent), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4631-L4659) and the [implementation](../../../JainFirst/Floer/TorusHomotopyAcyclic.lean).

## From a nonzero matrix entry to a path

The first factor of a product acts last. For a nonzero entry of $dh+hd$, at least one of the two product entries is nonzero. Its finite sum over the intermediate full chord then has a nonzero summand. The proof uses a single intermediate chord for both strips, covers both orders, and permits arbitrary field coefficients. No positivity of individual weights enters the argument.

Write $H(x)$ for the endpoint integral. In the native conventions the input is at positive infinity. Define the signed area by the limit of integrals over $[-n,n]\times[0,1]$. The [rigid limit](../../../JainFirst/Pairwise/StripFullWindowArea.lean#L171-L177) gives
$$A(u)+H(x)-H(y)=E(u)=\pi.$$
The energy is that of an actual isolated orbit of the differential. We choose a representative using its original translation quotient. For a counted relative strip the [full-width identity](../../../JainFirst/Pairwise/HamiltonianImageContinuationClassArea.lean#L116-L125) gives
$$A(u)+H(x)-H(y)=E(u)+\int \partial_s K(s,t,u)>-\pi.$$
The minus-sign threshold follows from nonnegativity of the energy, integrability of the signed curvature, and domination by the target maximum. Boundedness of the entire range of the integrals is used explicitly at the chosen neck. The ordinary endpoint integrals over a closed interval and the continuation endpoint integrals agree.

For each arrow the two levels have index sum zero and strictly positive corrected area. Induction on the nonempty transitive closure concatenates witnesses and cancels all intermediate endpoint terms. It keeps both full paths in every join. A closed path would have positive area and state index zero. With the stationary strip as source, the signed differences are $0-i=\mu$ and $0-A=\pi\mu$, forcing area zero. The same argument works for a loop of length one.

## Exact application and remaining geometry

Use $D(T)$ equal to [selectedCompactRelativeData](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean#L41-L70) at the same two selected members and the same relative parameter. The theorem uses its literal ends on $(-\infty,-T]$ and $[T+1,\infty)$. It permits different positive finite necks along the string. The [consumer](../../../JainFirst/Floer/TorusHomotopyAcyclicAudit.lean) starts with a finite sum of weights on physical relative strips. Their state index holds $T$ fixed. The autonomous summand uses the isolated strip fibres of the ordinary differential.

The application remains **Conditional**. The nonzero ordinary entry and the integrable curvature envelope with its bounded range are supplied separately by [#341](https://github.com/gexahedron/unit-vector-flows-lean/pull/341) and [#339](https://github.com/gexahedron/unit-vector-flows-lean/pull/339). The comparison with a stationary strip uses the matched-index and labelled class-area prerequisites of the based homotopy construction. The [closed class formula](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L734-L754) fixes the two signs and the factor of π. The finite homotopy count and those geometric comparisons remain inputs. The proof makes no assertion of transversality, gluing coverage or existence of that count.

## Verification

Native run `1797046855080116000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Floer/TorusHomotopyAcyclicAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 29 declarations, including 11 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48926560907, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48926560907/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/torus-homotopy-acyclic-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 5 --memory-mib 2300 --fresh
```
