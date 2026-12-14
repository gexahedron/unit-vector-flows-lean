# The selected diagonal at each vertex

[Source 4098cbbab](https://github.com/gexahedron/unit-vector-flows-lean/commit/4098cbbaba3596938ed00b358f854c4a6c37450f) in [PR #526](https://github.com/gexahedron/unit-vector-flows-lean/pull/526) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/f572077d465e3c44ca5d8ae25bb56fafe02d3f03/blueprint/index.html#vertex-zero--dual-numbers) `vertex-zero--dual-numbers`.

## The two fibres

Fix the member used for the [vertex numerator](../../../JainFirst/Unconditional/SelectedVertexQuadratic/Numerator.lean). Expand its matrix square at the distinguished chord. Parity eliminates every intermediate chord except (true, false). The two remaining entries are sums over all the isolated orbits with the indicated endpoints, including the case of empty fibres.

The swap of the last two factors acts on the actual chord paths. Its equivalence on isolated orbits identifies the two opposite fibres and carries their labelled classes by the class map in [the dual number argument](../../../JainFirst/Pairwise/VertexDualNumbers.lean).

## Specialization

Rewrite the numerator alternative and the goal with the same product. The previously checked specialization argument now applies directly to the complete sums at the original vertex. It evaluates fractions with invertible denominators. No evaluation of the whole rational function field in the dual numbers is needed. The conclusion concerns the single distinguished diagonal of the square.

## Verification

Native run `1797212568972660000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedVertexDiagonal/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 18 declarations, including 12 private ones, and checks 4 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49193554886, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49193554886/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base f572077d465e3c44ca5d8ae25bb56fafe02d3f03 \
  --contribution ci/lean/contributions/selected-vertex-diagonal-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
