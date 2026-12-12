# Comparing the two incidence orders

[Source 86d618919](https://github.com/gexahedron/unit-vector-flows-lean/commit/86d618919ce1b01c7a0ff6db9dcd65a447da450a) in [PR #350](https://github.com/gexahedron/unit-vector-flows-lean/pull/350) treats `vertex-zero--incidence-order`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--incidence-order), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4531-L4666) and the [implementation](../../../JainFirst/Pairwise/VertexOrderComparison.lean).

## From paths to a change of basis

A nonzero entry of the $(n+1)$st power of the error matrix gives $n+1$ distinct endpoints of a directed path starting at the input. The induction extends a nonzero summand. Repeating an earlier endpoint would give a nonempty cycle. A path with more endpoints than chords is impossible, so the error is nilpotent. This also covers a matrix with no nonzero entries. The argument does not assume that the ordinary operator squares to zero.

For each order, the based homotopy equation now makes the reverse map times the forward map a unit. The forward map is injective, and the bound on the number of auxiliary chords makes it surjective. Moving the scalar square across this intertwiner determines the square of the *same* auxiliary operator on every auxiliary vector. Pull back the equality of the two scalar actions along the first injection and evaluate on the constant one vector at an ordinary chord. Cancel the identical summands off the chosen vertex.

## Application and remaining hypotheses

The [independent consumer](../../../JainFirst/Pairwise/VertexOrderComparisonAudit.lean) checks a literal transposition with a single character on edges. Each incidence enumeration is read as its underlying edge map. The ordered inverse units give the input to the same local matrix. Its diagonal square entry at $(\mathrm{false},\mathrm{false})$ is the function used in both sums, as in [the prescribed-height matrices](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L103-L114). The comparison never substitutes a permutation symmetry of individual counts for this assertion.

The two original [ordinary carriers](../../../JainFirst/Pairwise/GraphNativeCount.lean#L74-L96) may be different types. The audit takes their respective equivalences to tuples of Boolean pairs. It obtains nonemptiness and converts the natural cardinal bound $4^{|V|}$ into the two dimension inequalities. The parameter spaces in [the selection interface](../../../JainFirst/Unconditional/CylindricalEndData/Interfaces.lean) allow the same auxiliary datum to be kept when varying the lower parametrization. The theorem requires one auxiliary matrix, including the same character and caps or their already identified change of basis.

The application remains **Conditional**. It uses both actual split square identities ([#348](https://github.com/gexahedron/unit-vector-flows-lean/pull/348)), the acyclicity deduction ([#349](https://github.com/gexahedron/unit-vector-flows-lean/pull/349)) together with its underlying based and chain equations, and the common auxiliary selection ([#340](https://github.com/gexahedron/unit-vector-flows-lean/pull/340)) with the chord bound. The two based comparisons may use separate forward, reverse and homotopy counts. This argument supplies none of their analytic constructions.

## Verification

Native run `1797047017287806000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/VertexOrderComparisonAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 4 declarations, including 1 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48926784235, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48926784235/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/vertex-order-invariance-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 5 --memory-mib 1900 --fresh
```
