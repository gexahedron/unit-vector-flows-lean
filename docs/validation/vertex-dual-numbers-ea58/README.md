# The dual-number test on the two crossing fibres

[Source ba707b38d](https://github.com/gexahedron/unit-vector-flows-lean/commit/ba707b38d351187fe43ab9bbe4a48bb754797d16) in [PR #344](https://github.com/gexahedron/unit-vector-flows-lean/pull/344) treats `vertex-zero--dual-numbers`. Compare the [statement at 3eed755ee](https://github.com/gexahedron/unit-vector-flows-lean/blob/3eed755eebd19b92befc5eeb47feaf47ca84dae9/blueprint/index.html#vertex-zero--dual-numbers), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4675-L4718) and the [implementation](../../../JainFirst/Pairwise/VertexDualNumbers.lean).

## Exact implication

For the fixed vertex, let $x,y,z$ denote the actual nonzero edge units in the chosen incidence order. The only outstanding input to the native theorem is the [numerator alternative](../../../JainFirst/Pairwise/VertexInvariantQuadratic.lean#L87-L105) at that vertex. Its nonzero branch asserts $xyzq=x^2+xy+y^2$. The application is Conditional because the required comparison of incidence orders remains open.

The matrix has output rows and input columns. The audited diagonal is the product of its two opposite crossing entries between the actual prescribed height chords $(\mathrm{false},\mathrm{false})$ and $(\mathrm{true},\mathrm{false})$. [The four-chord support theorem](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L167-L184) discards the other terms. The audit uses [the physical swap on every isolated orbit](../../../JainFirst/Pairwise/NativeHeightCompletedSwap.lean#L111-L131), with the original height, complex structure, antipode and factor symmetry. Its endpoint equalities follow from [the action on the physical endpoints](../../../JainFirst/Pairwise/TrineFrozenEndNeighbourhoods.lean#L99-L102). The proof checks the numerator alternative on these very entries using the same two binary coefficient vectors for all three orders.

## Closed weights and the test

If the forward fibre is empty, the product vanishes. Otherwise reindex the return sum by the entire swap equivalence and use a single forward orbit $j$ as reference. Two identities suffice.

* The product of its weight with the weight of its swapped image is a monomial $c$ because the [signed endpoint chains](../../../JainFirst/Pairwise/NativeSelectedStageChainClass.lean#L71-L91) cancel.
* For every $i$ the difference $[i]-[j]$ is closed. The original weights on that difference agree with the [integer evaluation](../../../JainFirst/Pairwise/NativeVertexCompletedCharacter.lean#L77-L84). The [swap on closed classes](../../../JainFirst/Pairwise/NativeVertexCompletedCharacter.lean#L108-L120) exchanges the final two variables in the same signed exponent. No open weight has to be a Laurent monomial in this gauge.

Summing gives $q=cS(x,y,z)S(x,z,y)$. To test an identity in the fraction field, the proof constructs a relation between its elements and dual numbers. A witness consists of a numerator and denominator with the latter mapping to a unit. Cross multiplication and injectivity of the polynomial embedding prove uniqueness. Addition, multiplication and integer powers of the relevant units preserve the relation. This specializes the required finite sums without extending evaluation to the entire fraction field.

The [binary pairing lemma](../../../JainFirst/Pairwise/GenericCirculation.lean#L141-L160) gives two assignments reading $(1,0)$ and $(0,1)$ on the first two coefficient vectors. Their linear combination with coefficients $1$ and $ω+η$ sends the three forms to $1,ω+η,ω^2+η$ respectively, by [binary conservation](../../../JainFirst/Pairwise/GenericGraphCirculation.lean#L95-L110). Here $η^2=0$ and $ω^2+ω+1=0$. Lean takes $ω$ in an algebraic closure of the binary field. This realizes the same four-element subfield.

All three values are units. The constant term of the swapped sum is the square of the constant term of the first sum. If their product times a unit has zero constant term, both constant terms vanish. Their product is then zero, whereas the proposed numerator maps to $η$. This contradiction eliminates the nonzero branch. No argument about an arbitrary choice of a new height datum is used.

## Verification

Native run `1797042959315449000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/VertexDualNumbersAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 43 declarations, including 35 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48920183985, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48920183985/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 3eed755eebd19b92befc5eeb47feaf47ca84dae9 \
  --contribution ci/lean/contributions/vertex-dual-numbers-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5500 --fresh
```
