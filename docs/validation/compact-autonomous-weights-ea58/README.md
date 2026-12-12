# Autonomous compact continuation coefficients at the three ends

[Source 96756ccb9](https://github.com/gexahedron/unit-vector-flows-lean/commit/96756ccb99acf1bf84350f2bbc93169aa12cba1f) in [PR #355](https://github.com/gexahedron/unit-vector-flows-lean/pull/355) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/865d9eac4025a8ce2d090ac013b74649b0a189a5/blueprint/index.html#compact-comparisons--autonomous-weights) `compact-comparisons--autonomous-weights`.

## Which evaluation is used

Fix G, its incident labelling φ, the proper stage s, the edge e outside s, and the installed edge units f. Keep every selected member, end parameter p, cylindrical parameter b and continuation parameter. Write x for the input at chordFinish and y for the output at chordStart. The [compact physical evaluator](../../../JainFirst/Unconditional/ContinuationBoundaryWeights/CompactPhysicalEndpointEvaluation.lean#L42) applies the global trace character to the labelled polygon class with negative degree. Use the existing upper support equality to read the analytic boundary in these labels. At the literal trace support this equality is reflexivity.

[physical_autonomous and physical_orbit](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactPhysical.lean#L51) apply that evaluator to u.toContinuation. Both complete paths and the physical map agree pointwise. On a nonstationary strip the value is exactly the trace evaluation on the orbit represented by u. The inclusion of the labelled class fixes the reference cap convention. There is no comparison of independently chosen evaluations.

## Reading the endpoint bases

Write χ for stripWeight f. For each of the three pairs, the same computation applies at either end of either directed continuation. All the character changes are functions of the full generators. They require no choice of perturbation or new weight.

* **Incoming torus and sphere.** Use the [ordinary incoming formula](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactPhysical.lean#L95) at s and at insert e s, respectively, in the false trace labels. The compact value is χ(g y) times the original graph strip weight times χ(g x)⁻¹. Here g is nativeTraceEndFalseNormalizationGauge for the supplied ordinary member. The equality holds before taking translation orbits.
* **Outgoing sphere.** The ordinary side in physical coordinates is the member obtained by transporting the inserted stage under the edge isotopy. [ordinary_outgoing](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactPhysical.lean#L115) uses [the representative and gauge theorem](../../../JainFirst/Pairwise/OutgoingSelectedFrame.lean#L111). The generator equivalence and each quotient homeomorphism m use that same motion. Given any physical representative v, use the inverse image of its orbit under m. The exponent in the physical labels minus the ordinary matrix exponent equals g x − g y. The resulting factors are χ(−g y) on the left and χ(−g x)⁻¹ on the right. This sign accounts for writing the original comparison in exponents.
* **Cylindrical sides.** [cylindrical_outgoing and cylindrical_incoming](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactCylindrical.lean) rewrite the installed moving weight for the actual full-moduli maps in terms of the compact continuation inclusion. The outgoing index is 0. The incoming indices are the successors of the two members of Fin 2. In each case the left unit is χ(g y) and the right unit is χ(g x)⁻¹ for the existing native trace end gauge, independent of b. The same Q, p, test window and edge units occur on both sides.
* **Stationary strips.** [physical_stationary](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactPhysical.lean#L75) proves equality of the two full paths, zero labelled contribution and weight one. Any prescribed diagonal units cancel. A chord can vary with its time coordinate. There is no stationary point in the nonstationary quotient.

The six directed comparisons use just these endpoint pairs. The incoming and outgoing auxiliary spheres and ordinary torus use the same bases again on the three round trips. The calculations concern autonomous components and do not assume count identities, isolation or identity-face regularity.

## Verification

Native run `1797074794282149000` checked 3 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/AutonomousContinuationWeights/CompactAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 45 declarations, including 38 private ones, and checks 7 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48968655735, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48968655735/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 865d9eac4025a8ce2d090ac013b74649b0a189a5 \
  --contribution ci/lean/contributions/compact-autonomous-weights-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
