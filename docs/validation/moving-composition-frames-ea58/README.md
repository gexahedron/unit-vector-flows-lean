# Uniform moving frames on the retained composition pairs

[Source d22384470](https://github.com/gexahedron/unit-vector-flows-lean/commit/d22384470489536a814e82558436e5ddd81c0c37) in [PR #407](https://github.com/gexahedron/unit-vector-flows-lean/pull/407) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/cc0a339ab2c18b3e898a87ef5973bfe8adaef78c/blueprint/index.html#continuation-homotopies--composition-uniform-frames) `continuation-homotopies--composition-uniform-frames`.

## The pair and the choice of frames

In the [moving composition of v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2890-L2917) the common full chord is constant because its Hamiltonian is zero. Fix the end data, stage, two regular parameters, order and relative parameter. Use [the same rigid pairs](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Pairs.lean) as for the error bound. The two components are literal solutions of the original members with the actual fixed-state index zero. Their shared chord and both outer chords are retained.

[Admission](../../../JainFirst/Unconditional/MovingCompositionFrames/Admission.lean) uses the [fixed-pair construction in #342](../../../JainFirst/Validation/CompositionSelectedInitialRestoration.lean). It supplies the common chart, two flattened boundary planes, the preglue and two certified transports. The matrix satisfies the original splice identities on the neck and on each translated exterior. These transports and the coefficient domain are fixed before the length is varied. The physical tube is read on the whole fibre ball by the gauge acting on the fixed readout. The clock comes from the actual moving lower profile.

[The selected family](../../../JainFirst/Unconditional/MovingCompositionFrames/Values.lean) exists for either order. The [common estimates](../../../JainFirst/Unconditional/MovingCompositionFrames/Bounds.lean) hold for every such choice. On the finite carrier take a positive radius below all the chosen radii, a common bound for frame norms and the first derivatives of matrices and features, and a common lower threshold for the neck. These arguments work for the empty carrier as well.

## The exact equation

[MovingEquation](../../../JainFirst/Unconditional/MovingCompositionFrames/Retained.lean) is the original completed equation for the translated member with its actual lower track and fixed upper brane. The source is the weighted strip completion with its actual boundary trace planes. The target uses fourth powers against the restriction of volume to the open strip. On the dense smooth core the equation reads the physical residual in the actual frame multiplied by $e^{\delta |s|}$. In particular its centre is the chosen preglue and its value there is exactly this framed weighted defect. Smoothness holds on the coordinate region. No change of the source norm, weight or centre of the exponential enters the argument.

[The application](../../../JainFirst/Unconditional/MovingCompositionFrames/Application.lean) invokes [the geometric and ambient residual estimate](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Application.lean) with the very same preglue function obtained from those frames. It retains a single threshold for the bounds, both traces, both full outer chords, both exterior formulas and the ambient estimate. As in that estimate the original positive weight is chosen below one before selection. The calculation of the small norm in the varying frame, the inverse estimate and the collar are distinct subsequent arguments.

## Verification

Native run `1797119646635428000` checked 6 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingCompositionFrames/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 575 declarations, including 473 private ones, and checks 14 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49042718977, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49042718977/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base cc0a339ab2c18b3e898a87ef5973bfe8adaef78c \
  --contribution ci/lean/contributions/moving-composition-frames-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
