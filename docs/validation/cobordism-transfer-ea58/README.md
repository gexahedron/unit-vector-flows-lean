# Transfer of the kernel inclusion on the selected cylinder

[Source 3709d620a](https://github.com/gexahedron/unit-vector-flows-lean/commit/3709d620ae127d8312b66b98a0d6d289fa27d9c9) in [PR #509](https://github.com/gexahedron/unit-vector-flows-lean/pull/509) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/b1d54e6a0ce15115e45eb093cf378c238a2c2ea2/blueprint/index.html#cobordism-transfer) `cobordism-transfer`.

## Scope

[The transfer theorem](../../../JainFirst/Unconditional/CobordismTransfer/Paper.lean) fixes the regular cylindrical data, the two selected moving members, the regular incoming relative parameter and a single coefficient character. At this edge it uses the incoming compactification for precisely those selection windows. The lemma `selectedIncomingCompactification_of_signed` constructs that input from regularity and the signed ends. The chain maps, the homotopy and the off-diagonal identity are conclusions of the preceding geometric arguments.

The incoming block order is the inserted sphere followed by the unmodified torus. The outgoing operator is the one read on its full end space. Write `Acyclic d` for the inclusion of the kernel of the operator in its image.

## Comparison

1. [Use the selected counts](../../../JainFirst/Unconditional/CobordismTransfer/Cylinder.lean) in the two chain-map equations and the incoming homotopy. The forward change of coordinates on the complementary end cancels its inverse in the composite. Thus the same two maps give a retract of the total triangular operator from the outgoing one.
2. [Read the three blocks](../../../JainFirst/Unconditional/CobordismTransfer/Blocks.lean) by testing a vector supported on each summand in turn. This identifies the diagonal and off-diagonal operators with those in the [weighted boundary identity](../../../JainFirst/Unconditional/CobordismTransfer/Cross.lean).
3. [Apply the retract](../../../JainFirst/Unconditional/CobordismTransfer/Retract.lean) to obtain the total incoming inclusion from the outgoing inclusion. The off-diagonal identity then permits each of the two implications between the individual incoming inclusions.

There is no square-zero assumption. The later comparison of these auxiliary ends with the original ordinary stage complexes is a separate step.

## Verification

Native run `1797203995853920000` checked 6 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CobordismTransfer/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1058 declarations, including 984 private ones, and checks 8 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49178094176, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49178094176/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base b1d54e6a0ce15115e45eb093cf378c238a2c2ea2 \
  --contribution ci/lean/contributions/cobordism-transfer-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
