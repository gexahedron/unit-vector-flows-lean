# Common frame bounds on the retained three compact comparisons

[Source 42c78e6e4](https://github.com/gexahedron/unit-vector-flows-lean/commit/42c78e6e418366c4adbbddbcdc17948a35c68f36) in [PR #445](https://github.com/gexahedron/unit-vector-flows-lean/pull/445) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/212195692cf41fdc810391295821d3f5ac22e91d/blueprint/index.html#compact-homotopies--composition-uniform-frames) `compact-homotopies--composition-uniform-frames`.

## Application to v2

The [frame theorem](../../../JainFirst/Unconditional/CompactCompositionFrames/Paper.lean) works over the [three ordered rows](../../../JainFirst/Validation/OriginalCompactPaperBasedTrips.lean#L89-L120) in the [base audit](../../compact-bases-20261213.md). Each row retains the outer and middle datum, the prescribed directions and the fixed relative coordinate. The two auxiliary sphere ends have indices 2 and 0. The ordinary torus is at the stage before insertion.

[The family selection](../../../JainFirst/Validation/OriginalCompactPaperComposition.lean) constructs equations on the entire matched carrier using the original nondegenerate outer datum in each row. This is possible before restricting to the retained finite rigid carriers. On those carriers [the common bounds](../../../JainFirst/Unconditional/CompactCompositionFrames/Bounds.lean#L77-L133) give a positive radius, a bound and a common starting length. Each radius is a lower bound for the tube of the actual restored equation at the given length. The family bound is the maximum of the bounds on the preglue differential, frame differential, frame norm and coefficient feature jet. The pointwise inequalities are the conclusion of `Family.common_at`.

The result exhibits the selected family itself. The inverse argument accepts this very choice. This estimate over a finite retained carrier does not establish finiteness of the full continuation counts. The hypotheses here are the positive retained weight and the finiteness of the three carriers in the original statement.

## Verification

Native run `1797149108663400000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactCompositionFrames/PaperAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 4 declarations, including 3 private ones, and checks 1 required public signature. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49085211327, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49085211327/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 212195692cf41fdc810391295821d3f5ac22e91d \
  --contribution ci/lean/contributions/compact-exact-frame-bounds-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 5000 --fresh
```
