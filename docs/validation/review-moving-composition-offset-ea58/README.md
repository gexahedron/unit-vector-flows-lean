# Completed residual of a moving composition

The [source from #431](https://github.com/gexahedron/unit-vector-flows-lean/commit/c57c2b92bbbab73a3acd84925fe6d49f4f43d0b3) advances [moving composition coverage](../../../blueprint/index.html#continuation-homotopies--composition-coverage). This is supporting evidence. The action stays Open.

## Application

The [offset estimate](../../../JainFirst/Unconditional/MovingCompositionFrames/Offset.lean) accepts the exact family of moving frames at both fixed members and at the selected relative parameter. It compares the norm of the completed residual at zero with the weighted physical error on the very same preglue. The comparison constant depends only on the chosen coefficients. Finiteness of the actual rigid pairs supplies a common upper bound. The [estimate in ambient coordinates](../../../JainFirst/Unconditional/MovingCompositionFrames/Application.lean) therefore gives exponential decay after a common threshold. No new frame or state is chosen.

This is the smallness estimate at which the inverse bound can be applied. It does not show that an approaching sequence lies on the resulting correction curve.

## Verification

Fresh local run `1797150701435650000` checked the implementation and [its auditor](../../../JainFirst/Unconditional/MovingCompositionFrames/OffsetAudit.lean) with warnings as errors. The [transcript](audit.txt) covers 47 declarations, 39 private, including all five authored local instances. The public theorem has an expanded type and a proof fingerprint. Its recursive axiom union and the union for all declarations are `propext`, `Classical.choice` and `Quot.sound`. The [receipt](checked.json) records the source, compiler, inputs and outputs. A separate check compared the owned files with Git, checked the type and proof fingerprints against the theorem row and checked 96,877 inherited files. The [Linux replay](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49073510809/attempts/1) is separate.

Reproduce in an isolated checkout of the pinned source with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base be003da94284e388121b7a70cfbd642357ff3a7f \
  --contribution ci/lean/contributions/moving-composition-held-offset.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
