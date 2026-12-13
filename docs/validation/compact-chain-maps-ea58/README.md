# The chain identities for the six compact continuation maps

[Source 27a09e09a](https://github.com/gexahedron/unit-vector-flows-lean/commit/27a09e09accd93bd1a700fb839b481d931967ab5) in [PR #508](https://github.com/gexahedron/unit-vector-flows-lean/pull/508) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/b1d54e6a0ce15115e45eb093cf378c238a2c2ea2/blueprint/index.html#compact-comparisons--chain-map-identities) `compact-comparisons--chain-map-identities`.

## Statement and parameters

[The application](../../../JainFirst/Unconditional/CompactChainMaps/Paper.lean) fixes the same regular ordinary family, end member, cylindrical selection, six compact families, primary choices, and coefficient character as the [paper round trips](../../../JainFirst/Validation/OriginalCompactPaperBasedTrips.lean). It gives both [chain identities](../../../JainFirst/Unconditional/CompactChainMaps/Counts.lean) for each row. Each conclusion includes finiteness of the chord spaces and all the counted fibres. The equality holds for every finite enumeration and every vector of input coefficients.

| Base | Intermediate datum | Primary parameters in increasing strip coordinate |
| --- | --- | --- |
| Auxiliary incoming sphere at index 2 | Ordinary sphere | `bt'`, `bt` |
| Auxiliary outgoing end at index 0 | Transported ordinary sphere | `bo`, `bo'` |
| Ordinary torus | Auxiliary torus at index 1 | `bu'`, `bu` |

The [selection argument](../../../JainFirst/Unconditional/CompactChainMaps/Primary.lean) uses the intersection provided by `exists_indexed_primary_and_paper_relative`. It reorders fixed equations by the exact brane and support equalities. There is no change of a relative trajectory. The two directed members need no extra choice of a generic parameter after the first selection.

A fixed equation has input at the positive end and output at the negative end. Thus the member called `reverse` by `RoundTrip` carries a column from the base to the intermediate space. The member called `forward` carries a column back to the base. This gives the order of composition in the manuscript. The [coefficient](../../../JainFirst/Unconditional/CompactChainMaps/Labels.lean) is evaluated on the same signed square for a rigid member and on the chosen nonstationary representative of an isolated orbit. The latter is invariant under translation.

## Geometric argument

1. Supply regularity on the full upper image by transporting the strip equation and its linearization. This includes the coupled outgoing isotopy. The ordinary endpoint argument works at the empty stage as well.
2. At index zero the matched energy formula and isolation give finiteness. At index one the difference of the source and retained indices is even, and the signed area and energy inequalities force equality. Equality excludes missing energy and hence concentration.
3. A broken limit consists of one rigid member and one isolated autonomous orbit. The latter can occur on either side. The selected directional estimates at a rigid member give the growing-weight inverse on the same parameter. The physical collars give continuous correction curves and coverage for those very profiles.
4. The full intermediate chord and signed class are retained in the gluing argument. The corrected curves have index one and the product coefficient. The cut of the original index-one locus now gives zero total weight. The two sums agree in characteristic two, which is the chain-map equality on each column.

No homotopy or square-zero identity is assumed. The count of the parameterized solutions for each based homotopy has its own action.

## Verification

Native run `1797202495076120000` checked 46 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactChainMaps/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1735 declarations, including 1497 private ones, and checks 119 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49175439518, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49175439518/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base b1d54e6a0ce15115e45eb093cf378c238a2c2ea2 \
  --contribution ci/lean/contributions/compact-chain-maps-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
