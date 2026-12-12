# Energy of a nonzero split entry

[Source 5982e8b7c](https://github.com/gexahedron/unit-vector-flows-lean/commit/5982e8b7cc61e1797304a823085f2814d18228b7) in [PR #341](https://github.com/gexahedron/unit-vector-flows-lean/pull/341) treats `vertex-zero--crossing-energy`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--crossing-energy), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4631-L4645) and the [implementation](../../../JainFirst/Pairwise/CrossingEnergy.lean).

## Which entries and strips are involved

The conclusion is existential. The hypothesis is nonvanishing of the entire sum of `stageModuliWeight` on the isolated strips from the given graph chord $x$ to $y$. The audit instantiates this with `(nativeBaseCounts …).matrix f y x`, in that order, using the original matrix's own finite carrier. The proof allows any field. In the application at a vertex $v$ the local character is exactly the inverse of the three incoming edge characters in order $φ(v)$.

There is one $D$ throughout. The Hamiltonian and complex structure equations are the split equations for the given product datum. The four local chords are the [prescribed height chords with native labels](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L42-L49). The local hypotheses have the following sources.

* Expanding [the finite count](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L101-L112) gives `crossingEntry`. Its vanishing off the four ordered crossings is [the support theorem](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L167-L184) at the indicated character.
* The [original local packet](../../../JainFirst/Pairwise/NativeBaseStageOriginalPacket.lean#L26-L58) includes energy $π$ on the whole crossing fibres. It occurs in [the same joint choice of datum and finite fibres](../../../JainFirst/Pairwise/TrineKleinHilbertHeightWholeFibreFinite.lean#L37-L61). The [local computation](../../../JainFirst/Pairwise/TrineHeightCrossCircleFinite.lean#L96-L126) pairs a strip with its equal-energy return under the swap. Their closed energy is $2π$. The [native version](../../../JainFirst/Pairwise/TrineHeightCrossCircleFinite.lean#L157-L199) transports this result to the displayed labels.

## Passing to the graph

Assume no isolated graph strip from $x$ to $y$ has energy $π$. In every admissible inactive sector, insertion of an isolated strip on the moving factor preserves isolation and energy. Reindexing the trine factor preserves this energy as well. Hence the local fibre in this sector contains no crossing of energy $π$. For crossing endpoints it must be empty. For other endpoints its entire weighted sum is zero by support, even if the fibre contains strips.

The original weight comparison `stageModuliWeight_insert_sum_zero` transfers this zero sum across the full inserted fibre. Then `sum_isolatedStrip_zero_of_inactive_sums` gives zero for the entire graph entry. Taking the contrapositive produces the required representative. This argument allows cancellation inside individual sectors and uses no choice of a second local perturbation.

## Verification

Native run `1797041025042302000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/CrossingEnergyAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 25 declarations, including 22 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48916853785, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48916853785/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/crossing-energy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5500 --fresh
```
