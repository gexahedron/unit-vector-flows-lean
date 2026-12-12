# The square of the split graph operator

[Source e0d747d77](https://github.com/gexahedron/unit-vector-flows-lean/commit/e0d747d774fed658ff8283937801bf071cd8871b) in [PR #348](https://github.com/gexahedron/unit-vector-flows-lean/pull/348) treats `vertex-zero--split-square`. Compare the [statement at 1bf0c7936](https://github.com/gexahedron/unit-vector-flows-lean/blob/1bf0c793696554c398e888f8db4293811f498929/blueprint/index.html#vertex-zero--split-square), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4532-L4553) and the [implementation](../../../JainFirst/Pairwise/OrdinarySplitSquare.lean).

## The literal operator

The statement concerns the square of `(nativeBaseCounts …).matrixOver f` on its own graph chords. The row is the output and the column is the input. The supplied `F` and `a` determine a single local datum, repeated at every vertex. Its original [local packet](../../../JainFirst/Pairwise/NativeBaseStageOriginalPacket.lean#L26-L58) supplies the indicated finite native fibres and parity on each isolated strip. The [ordinary base identities](../../../JainFirst/Unconditional/OrdinaryStage/BaseStage.lean#L47-L60) furnish exactly the Hamiltonian sum with zero constant and the block complex structure required here. Thus the proof applies to the split member of each retained order. It needs no re-selection of the weight or the symmetric datum.

The incidence equivalence φ is arbitrary. Apply the result to the original ordering and its two transpositions with the same ε, F, a, rigid fibres and edge units f. The individual graph carriers are allowed to differ. The coefficient at v is the actual square entry at (false,false) in the native height matrix. Its three character inputs are the inverses of the ordered incident edge units, as in the graph coefficient convention. This is the q used in the vertex comparison before any symmetry or vanishing argument.

## From native strips to a scalar

1. [The vertex calculation](../../../JainFirst/Pairwise/SplitSquareVertex.lean) transfers open stationary singletons from the transverse height to the reindexed family. It multiplies the four-by-four matrix using its known crossing support and [the reversal product](../../../JainFirst/Pairwise/NativeHeightReversedProduct.lean) at the same member. The scalar is the first diagonal entry even when one or both crossing counts vanish.
2. On the full graph, the [isolated-fibre equivalence](../../../JainFirst/Unconditional/PSS/NaryInactiveCount.lean) decomposes the sum by the active vertex. The inactive equalities have a unique proof when they hold. Stationary isolation supplies the corresponding open singleton in every such sector. When they fail the sector is empty. The proof sums all sectors and all isolated translation classes.
3. The graph character and product evaluation agree on closed classes. Apply the endpoint-gauge lemma once on the entire chord set. The actual representative map for each insertion identifies its polygon class with the assembled vertex class, whose inactive factors have weight one. Thus every summand receives the same ratio g(x)/g(y) for given endpoints. This ratio cancels at each intermediate chord and on the surviving diagonal.
4. [The finite matrix argument](../../../JainFirst/Pairwise/SplitSquareAlgebra.lean) uses the bijection from actual graph chords to tuples of Boolean pairs. Changes in distinct coordinates commute. Mixed products cancel in characteristic two. The remaining squares add to the claimed scalar identity.

The result gives the split square. Equality of that scalar across different incidence orders still uses the separate compact comparisons.

## Verification

Native run `1797049317743522000` checked all four owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/OrdinarySplitSquareAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 56 declarations, including 46 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48930334139, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48930334139/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 1bf0c793696554c398e888f8db4293811f498929 \
  --contribution ci/lean/contributions/ordinary-split-square-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 4 --memory-mib 2900 --fresh
```
