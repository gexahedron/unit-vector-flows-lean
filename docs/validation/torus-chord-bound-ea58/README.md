# Counting all torus chords near the split height

[Source f76020bd5](https://github.com/gexahedron/unit-vector-flows-lean/commit/f76020bd5ca727b32e7a4305336ed6772a871a72) in [PR #337](https://github.com/gexahedron/unit-vector-flows-lean/pull/337) treats `vertex-zero--torus-chord-bound`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--torus-chord-bound), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4564-L4585) and the [implementation](../../../JainFirst/Pairwise/TorusChordBound.lean).

## Which chords are counted

The endpoints are the given vertex constraint and the empty-stage product of equators in dart coordinates. The original enumeration fixes which dart is first at each vertex. The height axis in that coordinate has first component $-\varepsilon$ under the project's sign convention. All other components and axes vanish. Summation over the dart equivalence proves equality of the two Hamiltonians. The [ordinary base-stage result](../../../JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean) gives transversality for that precise product. Equality of Hamiltonians identifies the time-one flows and thus the two endpoint equations and their derivatives.

The four full local paths, the native label equivalence, and the block chord equivalence identify the reference fibre with functions from the vertex set to two bits. This gives cardinality $4^{|V|}$, including all chord paths.

## One neighbourhood

For the linear heights, the ordered pair of endpoint parameters lies in a fixed compact space. The equality between the time-one image of the lower point and the upper point defines a closed set in the product with the height space. Near each original solution, take the height vector and the chart difference of the two endpoints together. The differential is injective by nondegeneracy of the original endpoint pair. Local injectivity of this combined map gives at most one solution of each nearby height equation in that neighbourhood.

Project the part of the closed set outside the union of the interiors of these neighbourhoods to the height space. This projection is closed by compactness, and misses the original height. Each solution over the complementary open neighbourhood therefore lies in at least one original neighbourhood. Assigning any one of these to it is injective within each fibre. This argument also works for an empty original fibre.

Initial evaluation identifies full Hamiltonian chords with the endpoint solutions because both endpoint parametrizations are injective. The resulting embedding proves finiteness before the use of natural-number cardinality. The neighbourhood works for every compatible almost complex structure with the specified nearby Hamiltonian. This does not choose a transverse height for the other ends.

## Verification

Native run `1797039599993170000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/TorusChordBoundAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 53 declarations, including 48 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48914306873, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48914306873/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/torus-chord-bound-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
