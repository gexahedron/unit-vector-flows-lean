# The invariant numerator at a cubic vertex

[Source 80a402b5b](https://github.com/gexahedron/unit-vector-flows-lean/commit/80a402b5bae4c1f641af5cd88262a88ffa41b1e5) in [PR #333](https://github.com/gexahedron/unit-vector-flows-lean/pull/333) treats `vertex-zero--invariant-quadratic`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--invariant-quadratic), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4675-L4689) and the [implementation](../../../JainFirst/Pairwise/VertexInvariantQuadratic.lean).

## Application to the selected vertex

The chosen incidence bijection is used throughout. The three values in `vertex_numerator` are the original units of the graph's circulation. The proof uses their nonvanishing and the vertex sum from `GenericGraphCirculation`. In particular it requires no freely variable circulation at the chosen vertex.

Write the six coefficients as the binary triples $a,b$ for the inverse terms and the ratios. Clearing the three nonzero denominators and substituting $z=x+y$ gives $Ax^2+Bxy+Cy^2$. The coefficients lie in the image of the binary field. Interchanging $x,y$ tests $(A-C)z^2$. Interchanging $y,z$ tests $(B+C)x^2$. Both squares are nonzero. Hence $A=B=C$, giving either zero or $x^2+xy+y^2$. No algebraic independence argument or comparison on all assignments is needed.

This is a **Conditional** application. The original support theorem must supply one polynomial on the six degrees. At the selected datum the two changes of order must preserve the diagonal under this same polynomial. The consumer example spells out the product of opposite matrix entries in the three orders. Neither geometric claim is an output of the algebra proof. The separate dual-number exclusion also remains open.

## Verification

Native run `1797036361721525000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/VertexInvariantQuadraticAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 15 declarations, including 9 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of both required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48906941626, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48906941626/attempts/1) passed on merge checkout `fa43aa47d62c8eb42987f50c72ea4a5db324c82a`. Both source digests and the full audit match the local transcript. The [checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48906941626/artifacts/16586809419) has no failing root.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/vertex-invariant-quadratic-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
