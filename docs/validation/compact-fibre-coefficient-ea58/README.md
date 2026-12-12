# Uniform first-jet matrix for the selected compact homotopies

[Source 489985104](https://github.com/gexahedron/unit-vector-flows-lean/commit/489985104919e4fde0636afc4fef393ad99d851d) in [PR #369](https://github.com/gexahedron/unit-vector-flows-lean/pull/369) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/cb04a7a9713c03bd16b692bde923864fb0743391/blueprint/index.html#compact-homotopy--fibre-coefficient) `compact-homotopy--fibre-coefficient`.

## The estimate for the actual family

Fix a based round trip, its directed compact comparison families and their original selected members. Use their literal selectedCompactRelativeData, including both target-dependent Hamiltonians and both compatible structures. [The result](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactApplication.lean) quantifies over each relative parameter c. It therefore applies with each component of the single tuple from [the regularity argument](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactSelected.lean). It gives a common smaller closed fibre ball and a Lipschitz constant for every nonnegative neck and every point of the source strip, including its boundary. The three applications use the same fixed input data. One can take the least radius and greatest constant for this finite list.

The hypotheses describe the fixed smooth tube in the [original formula](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompactCoefficients.lean). Use the given inclusion and ambient normalization. The feature and its source differential range in a compact set of admissible jets, as supplied by the bounded frame data on the prescribed compact coordinate window. The common tube lies in the normalization domain and the vertical readout is injective there. The origin s is free. At this point the local longitudinal clock reads zero, so adding s restores the actual source and leaves the differential unchanged. The theorem needs no existence assertion for a splice, a frame or a solution.

## Reduction on unbounded necks

The [collar identities](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactBlend.lean) compare each original member with itself along its exact tails. The compatible structure of a blend is obtained by the same Cayley path. At equal gates it agrees when the endpoint structures agree, and at a constant extreme it reads only the corresponding endpoint. This matters when the two compact structures differ.

Take the [bounded representative](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Profiles.lean) (S,z) of (T,s). For each real displacement σ of size at most one the [profile comparison](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactProfiles.lean) preserves the switches at T+σ and s and both translated readings at s±(T+σ). The scale at the original displacement equals the representative scale times exp(S−T). Linearity in c absorbs the latter into a compact segment strictly for the auxiliary estimate. The equality is of functions on the target, so their target derivatives agree as well. The same c remains in the conclusion. The [ambient symbols](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Ambient.lean) agree with those of the representative on the smaller ball.

## The full first jet

The [matrix estimate](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Bound.lean) applies with the original fixed-boundary readout, independent of the two displacement parameters. Its [radial column](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Radial.lean) averages the full fibre differential of the zeroth order term between zero and the displaced value. Multiplication by this value recovers the difference from the actual centre even for nonzero residual. The [weighted identity](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Transfer.lean) permits the original weight at the retained δ. The longitudinal identity column, the actual transverse symbol and this radial column give the stated operator norm inequality. Restricting the real displacement to zero gives the same estimate there. [Claim #365](https://github.com/gexahedron/unit-vector-flows-lean/issues/365) tracks both fixed and moving applications.

## Verification

Native run `1797082474799142000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 36 declarations, including 29 private ones, and checks 7 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48980501798, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48980501798/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base cb04a7a9713c03bd16b692bde923864fb0743391 \
  --contribution ci/lean/contributions/compact-fibre-coefficient-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5800 --fresh
```
