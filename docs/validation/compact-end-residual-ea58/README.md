# The weighted physical residual at an interior compact breaking

[Source e8c830b01](https://github.com/gexahedron/unit-vector-flows-lean/commit/e8c830b017f6d17f2f199341fd28b6b5922ad1d3) in [PR #465](https://github.com/gexahedron/unit-vector-flows-lean/pull/465) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/c6df27de57c5d0de338edfb3b82e73fe2a7e5d15/blueprint/index.html#compact-homotopies--end-breaking-preglue-error) `compact-homotopies--end-breaking-preglue-error`.

## Application to v2

The [selected estimate](../../../JainFirst/Unconditional/CompactEndResidual/Paper.lean) fixes the same members and relative tuple on the [three required bases](../../compact-bases-20261213.md). These are `RW IW bt' bt c.1` at the incoming sphere, `RO IO bo bo' c.2.1` at the outgoing sphere and `IU RU bu' bu c.2.2` at the ordinary torus. The ambient inclusion is the original product of sphere inclusions. The exponent is the weight already fixed in the cylindrical packet.

The [configuration](../../../JainFirst/Unconditional/CompactEndResidual/Breaking.lean) specifies a positive interior parameter, a native solution for that parameter and the actual parametrized autonomous strip sharing its full chord on the appropriate side. For the negative end the autonomous strip is attached to the output of the central member. For the positive end it is attached to the input. The estimate holds for every such pair, so it applies to the selected index −1 and index-one pairs and the actual chosen representatives. The endpoint chart depends only on the based outer data and the shared chord.

## The estimate

[The fixed relative datum](../../../JainFirst/Unconditional/CompactEndResidual/Outer.lean) is exactly autonomous far enough out on either end. The threshold may depend on the interior parameter. The rate certificate for the outer endpoint gives full end jets for both maps at the original weight. The [literal splice](../../../JainFirst/Unconditional/CompactEndResidual/Decay.lean) has zero residual outside the window of width two at half the gluing length, with the appropriate sign. On that window the exponential estimate uses the smaller of the two tail rates, which is still strictly larger than the weight.

The [physical norm](../../../JainFirst/Unconditional/CompactEndResidual/Window.lean) is the L4 seminorm of the ambient derivative of the inclusion applied to the native residual, multiplied by the two-ended weight at the original coordinate. Smoothness on the closed strip and the window support give a measurable L4 representative. For gluing length L, common rate r and weight δ, the bound is a fixed constant times exp(−(r−δ)L/2). Its limit is zero. Taking the finite intersection of the resulting tails gives one threshold for every configuration on the supplied list, even when some bases are absent.

This step keeps the parameter at its given interior value. The later equation must allow a genuine increment in that parameter and keep the same preglue, directed data and phase.

## Verification

Native run `1797159819657661000` checked 6 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactEndResidual/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 92 declarations, including 48 private ones, and checks 13 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49101665929, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49101665929/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base c6df27de57c5d0de338edfb3b82e73fe2a7e5d15 \
  --contribution ci/lean/contributions/compact-end-residual-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 4800 --fresh
```
