# The three compact based homotopy identities

[Source 11106df75](https://github.com/gexahedron/unit-vector-flows-lean/commit/11106df75cfd30bd2856b43061472d2fff222ea4) in [PR #513](https://github.com/gexahedron/unit-vector-flows-lean/pull/513) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/89a5bc94e877a4ad94825fe7c6483b17a2a6ff19/blueprint/index.html#compact-comparisons--based-homotopy-identities) `compact-comparisons--based-homotopy-identities`.

## Statement and selection

For each corrected row the finite operators satisfy \(1=G F+d h+h d\). The input labels a column. The positive-clock member \(F\) goes from the base to the intermediate space, and the negative-clock member \(G\) comes back. The Lean names `reverse` and `forward` refer to the order of the pieces on the physical strip. Consequently `reverse` acts first on a column.

| Base | Intermediate space | Parameters in order of action | Relative choice |
| --- | --- | --- | --- |
| Incoming auxiliary sphere, end 2 | Ordinary sphere | `bt`, `bt'` | `c.1` |
| Outgoing auxiliary sphere, end 0 | Transported ordinary sphere | `bo'`, `bo` | `c.2.1` |
| Ordinary torus | Incoming auxiliary torus, end 1 | `bu`, `bu'` | `c.2.2` |

The theorem uses the actual selected endpoint and stage data. The six indexed primary choices and the three regular relative choices come from `exists_indexed_primary_and_paper_relative`. Each instance uses the original weight, the same full chord paths and the same character as the fixed maps. The statement quantifies over all finite enumerations after establishing finiteness.

## Argument

1. Read the state index on the actual regular zero set. The positive index-zero locus is locally an interval. Index minus one gives isolated points. The only zero-length members at index zero are stationary, and length itself is a local coordinate there.
2. On the bounded and diverging necks, attach ordered levels to a single subsequence. The matched index and the signed area of the same squares force equality in the energy estimate. No concentrated energy remains. These alternatives also prove that the index minus one count is finite.
3. At infinite length the two index-zero members have the same intermediate chord. At a positive finite length the breaking consists of one relative member of state index minus one and one isolated autonomous orbit of index one. Only the orbit is translated. The solved neck increment stays in the relative member.
4. Use the actual correction curves, exhaustion and uniqueness to identify every end. The signed classes add on these curves, giving the product of the two weights. The stationary strip contributes one. The compact cut has total boundary weight zero in characteristic two. Its four terms give the displayed identity.

The moving proof supplies the interval count and the conversion to matrices. The compact proof supplies the classification, physical curves and class calculation for these particular data. The argument does not assume a square-zero differential, a homotopy identity or a cycle exclusion.

## Verification

Native run `1797207410600615000` checked 59 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactBasedHomotopies/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 8766 declarations, including 8388 private ones, and checks 139 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49183984084, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49183984084/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 89a5bc94e877a4ad94825fe7c6483b17a2a6ff19 \
  --contribution ci/lean/contributions/compact-based-homotopies-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
